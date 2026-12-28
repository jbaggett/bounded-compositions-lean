#!/usr/bin/env python3
"""Independent executable reading of PAPER.md §§2, 3 and 6.

Run with Python 3.10+ (stdlib) and g++ with C++17. No project imports.
Default: both passes over the requested ranges. --graph 2,2,2,3 for one graph.
The Python oracle and sampler send only graph parameters, expected stops and
sample indices to the embedded construction/verification loop. No path search.

Coordinates and strip indices in the implementation start at zero. PAPER line
numbers in CHECK refer to the version identified by SOURCE below.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
import random
import resource
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
SOURCE = "16d5e15cdfb231c28d7de010a29e5dafa9c974ca6fbc44a6ff5d798db1048f47"
REVISED = "be9507aa2ec69e96a805ff711fdbd72aaa7d7974b4afbe43ad03f74bace2d4e3"
ORDERS = tuple(permutations(range(3)))
TABLE = {
    ((2, 2, 2), 2): ("T2", ("002 110", "020 101", "200 011")),
    ((2, 2, 4), 4): ("Q2", ("013 121", "103 211")),
    ((2, 3, 3), 3): ("T3minus", ("102 120",)),
    ((3, 3, 3), 3): ("T3", ("012 210", "021 201", "102 120")),
}


def level(a, s):
    return [(i, j, s-i-j) for i in range(a[0]+1) for j in range(a[1]+1)
            if 0 <= s-i-j <= a[2]]


def normalize(a, s):
    lo = tuple(max(0, s-sum(a)+b) for b in a)
    b = tuple(min(x, s)-y for x, y in zip(a, lo))
    return lo, b, s-sum(lo)


def blocked(a, s, vertices):
    """Definitions 2.4–2.6. Pairs indexed by lexicographic rank in W."""
    lo, b, r = normalize(a, s)
    assert min(b) > 0 and normalize(b, r) == ((0, 0, 0), b, r)
    norm = [(x-lo[0], y-lo[1], z-lo[2]) for x, y, z in vertices]
    assert norm == level(b, r)
    assert normalize(a, sum(a)-s) == (tuple(max(0, x-s) for x in a), b, sum(b)-r)
    out = {}
    for p in ORDERS:
        i, j, k = p
        rows = defaultdict(list)
        for h, x in enumerate(vertices):
            rows[x[i]].append(h)
        assert sorted(rows) == list(range(lo[i], lo[i]+b[i]+1))
        for t in range(min(rows)+1, max(rows)):
            if len(rows[t]) == 2:
                out[tuple(rows[t])] = "corridor"
        c = b[i], b[j], b[k]
        for comp in (False, True):
            target = c, sum(c)-r if comp else r
            if target not in TABLE:
                continue
            name, pairs = TABLE[target]
            def image(x):
                return tuple(b[h]-x[h] if comp else x[h] for h in p)
            ranks = {image(x): h for h, x in enumerate(norm)}
            assert sorted(ranks) == level(*target)
            for pair in pairs:
                key = tuple(sorted(ranks[tuple(map(int, z))] for z in pair.split()))
                assert out.setdefault(key, name) == name
    for (i, j), kind in out.items():
        diff = sorted(x-y for x, y in zip(vertices[i], vertices[j]))
        assert (diff == [-1, 0, 1]) == (kind == "corridor")
    return out


def presentations(limit):
    for a in product(range(1, limit+1), repeat=3):
        m = max(a)
        for s in range(1, sum(a)):
            normalized = m <= min(s, sum(a)-s)
            if normalized or m <= 6:
                yield a, s


def instance(a, s, seed):
    vertices = level(a, s)
    n = len(vertices)
    stops = blocked(a, s, vertices)
    m = max(a)
    normal = normalize(a, s)[1] == a
    bucket = "non" if not normal else "small" if m <= 8 else "medium" if m <= 12 else "sample"
    sample = []
    if bucket == "sample":
        # Sample without replacement from the unordered pairs, independently
        # per presentation. Use identical pairs in the two passes.
        rng = random.Random(f"{seed}/{a}/{s}")
        ranks = rng.sample(range(n*(n-1)//2), 40)
        for rank in ranks:
            i = 0
            while rank >= n-1-i:
                rank -= n-1-i
                i += 1
            sample.append((i, i+1+rank))
        assert len(set(sample)) == 40
    pairs = 0 if not normal else len(sample) or n*(n-1)//2
    fields = [*a, s, n, int(normal), len(stops), len(sample)]
    for (u, v), kind in sorted(stops.items()):
        fields.extend((u, v, kind))
    for u, v in sample:
        fields.extend((u, v))
    return bucket, pairs, " ".join(map(str, fields))


# The inner loop makes tens of millions of complete paths. Build it in a
# temporary directory, leaving the entire implementation here in one file.
ENGINE = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using X = array<int,3>;
using Path = vector<int>;
int total(X x) {return x[0]+x[1]+x[2];}
int least(X x) {return min({x[0],x[1],x[2]});}
X sub(X x,X y) {return {x[0]-y[0],x[1]-y[1],x[2]-y[2]};}
X perm(X x,X p) {return {x[p[0]],x[p[1]],x[p[2]]};}
const X I{0,1,2}, JK{0,2,1}, IJ{1,0,2}, KIJ{2,0,1};
const X orders[] = {I,JK,IJ,{1,2,0},KIJ,{2,1,0}};
ostream& operator<<(ostream& f,X x) {return f<<x[0]<<","<<x[1]<<","<<x[2];}
Path rev(Path p) {reverse(p.begin(),p.end()); return p;}
Path part(const Path& p,int l,int r) {
    if(l<0 || l>r || r>int(p.size())) throw logic_error("invalid path slice");
    return Path(p.begin()+l,p.begin()+r);
}
void append(Path& p,const Path& q) {p.insert(p.end(),q.begin(),q.end());}
int endpt(const Path& r,int side) {return side?r.back():r.front();}
int len(const Path& r) {return int(r.size());}
bool all,expand;
map<string,long long> countCase;
#define HIT(label) (++countCase[label])
int origU,origV;
X origA, currentOrder;
int origS;
string phase;
[[noreturn]] void fail(int paper,int code,const char* expr) {
    cerr<<"FAIL "<<origA<<" s="<<origS<<" pass="<<(all?"all":"fixed")
        <<" "<<phase<<" pair ranks="<<origU<<","<<origV<<" view="<<currentOrder
        <<" PAPER.md:"<<paper<<" engine:"<<code<<" "<<expr<<"\n";
    throw logic_error(expr);
}
#define CHECK(line,cond) do{ if(!(cond)) fail(line,__LINE__,#cond); }while(false)

// A Family stores a concrete path and a DAG of replaceable subpaths.
// The alternatives in a slot must have exactly the SAME support and
// ordered ends. At a concatenation verify each factor separately and check
// the disjoint union and every junction on the actual concatenated path.
// Thus independent choices distribute over concatenation exactly. No choice
// is dropped because another succeeded. See choose() and join() below.
using Count = unsigned __int128;
string decimal(Count n) {
    if(n<10) return string(1,char('0'+n));
    return decimal(n/10)+char('0'+n%10);
}
Count plusCount(Count a,Count b) {
    CHECK(753,a+b>=a); return a+b;
}
Count timesCount(Count a,Count b) {
    CHECK(753,a && b && a*b/b==a); return a*b;
}
Count scripts=0,cycles=0,nonpaths=0,direct=0;
struct Family;
struct Slot {
    int start;
    bool reversed;
    shared_ptr<const Family> left,right;
};
struct Family {
    Path p;
    vector<Slot> slots;
    Count ways=1;
    Family()=default;
    Family(Path x,Count n=1):p(move(x)),ways(n){}
    void join(const Family& b) {
        for(auto slot:b.slots) {
            slot.start+=len(p); slots.push_back(move(slot));
        }
        append(p,b.p); ways=timesCount(ways,b.ways);
    }
    void flip() {
        reverse(p.begin(),p.end());
        reverse(slots.begin(),slots.end());
        for(auto& slot:slots) {
            slot.start=len(p)-slot.start-len(slot.left->p);
            slot.reversed=!slot.reversed;
        }
    }
    void choose(const Family& b) {
        CHECK(753,len(p)==len(b.p) && p.front()==b.p.front() && p.back()==b.p.back());
        Path a1=p, a2=b.p;
        sort(a1.begin(),a1.end()); sort(a2.begin(),a2.end());
        CHECK(753,a1==a2);
        auto first=make_shared<Family>(*this);
        slots={{0,false,first,make_shared<Family>(b)}};
        ways=plusCount(ways,b.ways);
    }
    // All replacements are disjoint and sit in the checked path in
    // exactly the indicated orientation. Every alternative child has
    // already been verified against its own box.
    void checkSlots() const {
        int end=0;
        Count count=1;
        for(auto& slot:slots) {
            auto& q=slot.left->p;
            CHECK(794,slot.start>=end && slot.start+len(q)<=len(p));
            end=slot.start+len(q);
            CHECK(794,slot.reversed?equal(q.rbegin(),q.rend(),p.begin()+slot.start):
                                    equal(q.begin(),q.end(),p.begin()+slot.start));
            count=timesCount(count,plusCount(slot.left->ways,slot.right->ways));
        }
        CHECK(794,count==ways);
    }
    Path unpack(Count rank) const {
        CHECK(794,rank<ways);
        Path out=p;
        for(auto& slot:slots) {
            Count radix=slot.left->ways+slot.right->ways, i=rank%radix;
            rank/=radix;
            Path sub=i<slot.left->ways?slot.left->unpack(i):slot.right->unpack(i-slot.left->ways);
            if(slot.reversed) reverse(sub.begin(),sub.end());
            copy(sub.begin(),sub.end(),out.begin()+slot.start);
        }
        return out;
    }
};
struct Stop {string kind; int line;};

// The rank of a point never changes. A frame gives local coordinates
// sign*(x[order]-origin). Reading a rank in the parent is the inverse map.
struct Frame {
    X a,order,origin;
    int s,sign;
    X local(X x) const {
        X d=sub(perm(x,order),origin);
        return sign==1?d:X{-d[0],-d[1],-d[2]};
    }
    X inverse(X y) const {
        X x;
        for(int i:I) x[order[i]]=origin[i]+sign*y[i];
        return x;
    }
    Frame change(X p=I,bool comp=false) const {
        Frame f{perm(a,p),perm(order,p),perm(origin,p),s,sign};
        if(comp) {
            f.sign=-sign; f.s=total(a)-s;
            for(int i:I) f.origin[i]+=sign*f.a[i];
        }
        return f;
    }
    int lo(int i=0) const {return max(0,s-total(a)+a[i]);}
    int hi(int i=0) const {return min(s,a[i]);}
    int left(int t) const {return max(0,s-t-a[2]);}
    int right(int t) const {return min(a[1],s-t);}
    bool has(X x) const {return total(x)==s && least(x)>=0 && least(sub(a,x))>=0;}
    int size() const {
        int n=0;
        for(int t=lo();t<=hi();++t) n+=right(t)-left(t)+1;
        return n;
    }
};
struct View {
    Frame f;
    vector<X> point;
    vector<Path> rows;
    vector<Path> strips;
    int top() const {return f.a[0];}
    X operator[](int u) const {return point[u];}
    const Path& row(int t) const {return rows.at(t);}
    bool inner(int u) const {
        auto& r=row(point[u][0]); return u!=r.front() && u!=r.back();
    }
    bool extreme(int t) const {return t==0 || t==top();}
    bool spoils(int u) const {return extreme(point[u][0]) && inner(u);}
};
struct Graph {
    X a;
    int s,n;
    bool normal;
    vector<X> w;
    vector<int> rank;
    vector<unsigned char> edges;
    vector<unsigned> seen;
    unsigned mark=0;
    array<View,12> views;
    vector<int> spoiled;
    vector<bool> boundary;
    map<pair<int,int>,string> oracle;
    vector<pair<int,int>> sample;
    unordered_map<uint64_t,Family> cache;
    unordered_map<uint64_t,Family> brackets;
    int index(X x) const {return x[0]*(a[1]+1)+x[1];}
    int id(const Frame& f,X y,int line) const {
        CHECK(line,f.has(y));
        X x=f.inverse(y);
        CHECK(line,least(x)>=0 && least(sub(a,x))>=0 && total(x)==s);
        int u=rank[index(x)];
        CHECK(line,u>=0 && w[u]==x && f.local(x)==y);
        return u;
    }
    bool edge(int u,int v) const {return edges[u*n+v];}
    View& view(X order,int sign=1) {
        for(auto& b:views) if(b.f.order==order && b.f.sign==sign) return b;
        fail(430,__LINE__,"unknown view");
    }
    View& change(const View& b,X p,bool comp=false) {
        return view(perm(b.f.order,p),comp?-b.f.sign:b.f.sign);
    }
    Path row(const Frame& f,int t) const {
        CHECK(436,t>=f.lo() && t<=f.hi());
        Path r; r.reserve(f.right(t)-f.left(t)+1);
        for(int y=f.left(t);y<=f.right(t);++y) r.push_back(id(f,{t,y,f.s-t-y},446));
        CHECK(464,len(r)==1+min({f.a[1],f.a[2],f.s-t,f.a[1]+f.a[2]-f.s+t}));
        return r;
    }
    // Equality of supports, prescribed ordered ends, and (2.2) on each edge.
    void verify(const Path& p,int u,int v,int size,int line) {
        CHECK(line,len(p)==size && size>0 && p.front()==u && p.back()==v);
        if(++mark==0) {fill(seen.begin(),seen.end(),0); ++mark;}
        int last=-1;
        for(int x:p) {
            CHECK(line,0<=x && x<n && seen[x]!=mark);
            CHECK(line,last<0 || edge(last,x));
            seen[x]=mark; last=x;
        }
    }
    void support(const Path& p,const Path& expected,int u,int v,int line) {
        verify(p,u,v,len(expected),line);
        for(int x:expected) CHECK(line,seen[x]==mark);
    }
    void boxPath(const Frame& f,const Family& z,int u,int v,int line) {
        z.checkSlots();
        verify(z.p,u,v,f.size(),line);
        for(int x:z.p) CHECK(line,f.has(f.local(w[x])));
    }
    void full(const Family& z,int u,int v,int line) {
        verify(z.p,u,v,n,line);
        z.checkSlots();
        if(expand) for(Count i=1;i<z.ways;i++) {
            verify(z.unpack(i),u,v,n,line);
            HIT("extra.expanded");
        }
    }
    Graph(X caps,int sum,int size,bool norm):a(caps),s(sum),n(size),normal(norm),
        rank((a[0]+1)*(a[1]+1),-1),edges(n*n),seen(n),spoiled(n),boundary(n) {
        for(int i=0;i<=a[0];i++) for(int j=0;j<=a[1];j++) for(int k=0;k<=a[2];k++)
            if(i+j+k==s) {
                X x{i,j,k}; rank[index(x)]=w.size(); w.push_back(x);
            }
        CHECK(357,int(w.size())==n && n>=3 && least(a)>0 && s>0 && s<total(a));
        // Independent of rows and rungs. On one level, L1 distance two
        // means exactly one +1 and one -1.
        for(int u=0;u<n;u++) for(int v=0;v<u;v++) {
            X d=sub(w[u],w[v]);
            edges[u*n+v]=edges[v*n+u]=(abs(d[0])+abs(d[1])+abs(d[2])==2);
        }
        int k=0;
        for(int sign:{1,-1}) for(X p:orders) {
            Frame base{a,I,{0,0,0},s,1};
            View& b=views[k++];
            b.f=base.change(p,sign<0);
            prepare(b);
        }
        for(int u=0;u<n;u++) {
            boundary[u]=least(w[u])==0 || least(sub(a,w[u]))==0;
            for(int i:I) {
                auto& b=views[2*i];
                CHECK(472,b.f.order[0]==i);
                int t=b[u][0];
                CHECK(472,b.inner(u)==views[2*i+1].inner(u));
                if(!normal) continue;
                CHECK(1361,b.inner(u) || boundary[u]);
                CHECK(1362,!boundary[u] || b.extreme(t) || !b.inner(u));
                if(b.spoils(u)) {
                    CHECK(1364,boundary[u] && 0<b[u][1] && b[u][1]<b.f.a[1]
                          && 0<b[u][2] && b[u][2]<b.f.a[2] && !spoiled[u]);
                    spoiled[u]=1<<i;
                }
            }
        }
    }

    void prepare(View& b) {
        const Frame& f=b.f;
        const int h=f.hi(), l=f.lo();
        currentOrder=f.order;
        for(int i:I) {
            CHECK(529,f.lo(i)<f.hi(i));
            int d=f.order[i], low=max(0,s-total(a)+a[d]), high=min(a[d],s);
            CHECK(668,f.lo(i)==(f.sign>0?low:a[d]-high));
            CHECK(669,f.hi(i)==(f.sign>0?high:a[d]-low));
            CHECK(679,f.hi(i)-f.lo(i)==high-low);
            if(normal) CHECK(1139,f.lo(i)==0 && f.hi(i)==f.a[i]);
        }
        b.rows.resize(h+1); b.strips.resize(h);
        for(int x=0;x<n;++x) {
            X q=f.local(w[x]);
            CHECK(388,id(f,q,388)==x);
            for(int i:I) {
                int j=f.order[i];
                CHECK(679,q[i]-f.lo(i)==(f.sign==1?w[x][j]-max(0,s-total(a)+a[j]):
                                         min(a[j],s)-w[x][j]));
            }
            b.point.push_back(q);
            b.rows[q[0]].push_back(x);
        }
        for(int t=l;t<=h;t++) {
            Path& r=b.rows[t];
            sort(r.begin(),r.end(),[&](int x,int y){return b[x][1]<b[y][1];});
            CHECK(446,r==row(f,t));
            CHECK(532,t==l || t==h || len(r)>=2);
            for(int z=1;z<len(r);z++) CHECK(493,edge(r[z-1],r[z]));
            if(least(f.a)>=2 && len(r)==2)
                CHECK(1193,f.s-t==1 || f.s-t==f.a[1]+f.a[2]-1);
            if(t==l) continue;
            const Path& prev=b.row(t-1);
            CHECK(480,f.left(t)==max(0,f.left(t-1)-1));
            CHECK(481,f.right(t)==f.right(t-1)-(f.s-t<f.a[1]));
            CHECK(491,abs(len(r)-len(prev))<=1);
            if(t>=l+2) CHECK(489,2*len(prev)>=len(r)+len(b.row(t-2)));
            CHECK(510,edge(prev.front(),r.front()) && edge(prev.back(),r.back()));
            CHECK(1189,least(f.a)<2 || len(r)!=2 || len(prev)!=2);
            for(int step:{1,-1}) {
                auto& from=step==1?prev:r;
                auto& to=step==1?r:prev;
                for(int x:from) {
                    int y=b[x][1], degree=0;
                    int target=step==1?min(y,f.right(t)):max(y,f.left(t-1));
                    bool found=false;
                    for(int z:to) {
                        CHECK(505,edge(x,z)==(b[z][1]==y || b[z][1]==y-step));
                        degree+=edge(x,z);
                        found |= b[z][1]==target && edge(x,z);
                    }
                    CHECK(539,degree>=1 && found);
                    CHECK(533,!b.inner(x) || degree==2);
                }
            }
            if(!normal) continue;
            auto& z=b.strips[t-1]; z=prev; append(z,r);
            auto key=[&](int x){return 2*b[x][1]+b[x][0];};
            sort(z.begin(),z.end(),[&](int x,int y){return key(x)<key(y);});
            for(int i=1;i<len(z);i++) {
                CHECK(1154,key(z[i])==key(z[i-1])+1 && edge(z[i-1],z[i]));
                if(i>=2) CHECK(1153,edge(z[i-2],z[i]));
            }
            for(int side:{0,1}) {
                int j=side?len(z)-2:0;
                CHECK(1155,minmax(z[j],z[j+1])==minmax(endpt(prev,side),endpt(r,side)));
            }
        }
    }

    // 3.1. Intersect with a single additional interval in local coordinates.
    // Each new row must be exactly the translated nonempty old intersection.
    Frame cut(const Frame& f,int i,int low,int high,int line) {
        HIT("3.1.cut");
        CHECK(line,0<=low && low<high && high<=f.a[i]);
        Frame g=f;
        g.a[i]=high-low; g.origin[i]+=f.sign*low; g.s-=low;
        CHECK(746,least(g.a)>0 && g.s>0 && g.s<total(g.a));
        for(int j:I) CHECK(line,g.lo(j)<g.hi(j));
        CHECK(767,g.size()<f.size());
        // For each old row intersect its column interval with the bound.
        // Count and containment also checked pointwise in boxPath.
        int size=0;
        for(int t=f.lo();t<=f.hi();t++) {
            if(i==0 && (t<low || t>high)) continue;
            int l=f.left(t), r=f.right(t);
            if(i==1) {l=max(l,low); r=min(r,high);}
            if(i==2) {l=max(l,f.s-t-high); r=min(r,f.s-t-low);}
            if(l>r) continue;
            int tt=t-(i==0?low:0), dy=i==1?low:0;
            CHECK(748,tt>=g.lo() && tt<=g.hi() && l-dy==g.left(tt) && r-dy==g.right(tt));
            size+=r-l+1;
        }
        CHECK(744,size==g.size());
        return g;
    }

    // A collision-free mixed-radix key on the requested domain.
    uint64_t key(const Frame& f,int u,int v) {
        uint64_t k=f.sign<0;
        for(int x:f.order) k=k*3+x;
        for(int x:f.origin) k=k*23+x;
        for(int x:f.a) k=k*23+x;
        // s is determined by origin, sign and the original level.
        return (k*n+u)*n+v;
    }

    // A new row coordinate leaves two possible column orders. Whenever
    // the proof keeps a fixed view, keep it for the induction as well.
    Family newView(const Frame& f,int u,int v) {
        Family z=extreme(f,u,v);
        if(all) z.choose(extreme(f.change(JK),u,v));
        return z;
    }
    Family extreme(Frame f,int u,int v) {
        const uint64_t k=key(f,u,v);
        auto old=cache.find(k);
        if(old!=cache.end()) { HIT("3.2.reuse"); return old->second; }
        X x=f.local(w[u]), y=f.local(w[v]);
        CHECK(753,u!=v && f.has(x) && f.has(y) && x[0]==y[0] && f.hi()>f.lo());
        CHECK(754,x[0]==f.lo() || x[0]==f.hi());
        if(x[0]==f.lo()) {
            HIT("3.2.complement");
            f=f.change(I,true);
            x=f.local(w[u]); y=f.local(w[v]);
        }
        int h=f.hi();
        CHECK(758,h==x[0] && h==y[0] && h>f.lo());
        bool backwards=x[1]>y[1];
        if(backwards) {swap(x,y); swap(u,v);}
        Path p=row(f,h), q=row(f,h-1);
        int c=x[1]-f.left(h), col=x[1], e=x[2];
        CHECK(760,p.at(c)==u && p.at(y[1]-f.left(h))==v && col<y[1]);
        int next=p.at(c+1);
        Family path;
        if(next==v) {
            Family d;
            if(h-1==f.lo()) {
                HIT("3.2.neighbors.row"); d=Family(q);
            } else {
                HIT("3.2.neighbors.induct");
                CHECK(765,len(q)>=2);
                Frame g=cut(f,0,0,h-1,767);
                CHECK(767,g.hi()==h-1 && row(g,g.hi())==q && g.lo()==f.lo());
                d=extreme(g,q.front(),q.back());
            }
            CHECK(768,edge(p.front(),q.front()) && edge(p.back(),q.back()));
            path=Family(rev(part(p,0,c+1)));
            path.join(d);
            append(path.p,rev(part(p,c+1,len(p))));
        } else {
            CHECK(776,y[1]>=col+2 && next==id(f,{h,col+1,e-1},776) && edge(u,next));
            if(e==f.a[2]) {
                HIT("3.2.delete");
                CHECK(779,f.lo(1)==col && f.s-h-f.a[2]==col);
                Frame g=cut(f,1,col+1,f.a[1],781);
                CHECK(780,g.size()+1==f.size() && row(g,h-1)==q);
                CHECK(781,g.hi()==h && row(g,h)==part(p,1,len(p)));
                path=Family({u});
                path.join(extreme(g,next,v));
            } else {
                HIT("3.2.split");
                CHECK(788,e<f.a[2] && e>=1 && col+2<=f.a[1]);
                int bridge=id(f,{h-1,col+1,e},786);
                int left=id(f,{h-1,col,e+1},786), right=id(f,{h-1,col+2,e-1},787);
                Frame g=cut(f,2,e,f.a[2],789).change(KIJ), b=cut(f,2,0,e-1,789);
                CHECK(790,g.lo()==0 && b.hi()==h && g.size()+b.size()==f.size());
                for(int z:{u,bridge,left}) CHECK(786,g.has(g.local(w[z])));
                for(int z:{next,v,right}) CHECK(787,b.has(b.local(w[z])));
                CHECK(793,edge(bridge,next));
                path=newView(g,u,bridge);
                path.join(extreme(b,next,v));
            }
        }
        boxPath(f,path,u,v,794);
        if(backwards) path.flip();
        cache.emplace(k,path);
        return path;
    }

    // A cycle is returned without a repeated initial vertex.
    Family cycle(View& b,int u,int v) {
        CHECK(812,b.f.a[0]==least(a));
        Family z=extreme(b.f,u,v);
        full(z,u,v,817);
        CHECK(817,n>=3 && edge(z.p.back(),z.p.front()));
        return z;
    }

    // 3.3. In the additional non-normalized sweep also give 3.2
    // every distinct extreme-row pair directly, even when nonadjacent.
    void section3() {
        phase="3.3";
        bool got=false;
        for(int i=0;i<6;i++) {
            View& b=views[i]; Frame f=b.f;
            if(f.a[0]!=least(a)) continue;
            currentOrder=f.order;
            CHECK(813,f.a[0]<f.a[1]+f.a[2]);
            CHECK(814,(len(b.row(f.lo()))==1)==(s>=f.a[1]+f.a[2]));
            CHECK(814,(len(b.row(f.hi()))==1)==(s<=f.a[0]));
            CHECK(815,len(b.row(f.lo()))>1 || len(b.row(f.hi()))>1);
            for(int t:{f.lo(),f.hi()}) {
                auto& r=b.row(t);
                for(int c=1;c<len(r);c++) {
                    if(got && !all) continue;
                    int u=r[c-1],v=r[c]; origU=u; origV=v;
                    HIT(t==f.lo()?"3.3.first":"3.3.last");
                    auto z=cycle(b,u,v);
                    cycles=plusCount(cycles,z.ways); got=true;
                }
            }
        }
        CHECK(815,got);
        if(normal) return;
        phase="3.2 direct";
        vector<bool> used(n*n);
        for(int i=0;i<6;i++) {
            View& b=views[i]; Frame f=b.f;
            currentOrder=f.order;
            for(int t:{f.lo(),f.hi()}) {
                auto& r=b.row(t);
                for(int c=0;c<len(r);c++) for(int d=c+1;d<len(r);d++) {
                    int u=r[c],v=r[d]; origU=u; origV=v;
                    int k=min(u,v)*n+max(u,v);
                    if(!used[k]) HIT("non.pairs");
                    else if(!all) continue;
                    used[k]=true;
                    CHECK(754,!oracle.count(minmax(u,v)));
                    auto z=extreme(f,u,v);
                    full(z,u,v,754);
                    nonpaths=plusCount(nonpaths,z.ways);
                    HIT("non.paths");
                }
            }
        }
    }

    // 6.1, including reversed requests in the two-row modification.
    Family strip(const Path& z,int u,int v) {
        int m=len(z), c=find(z.begin(),z.end(),u)-z.begin(),
            d=find(z.begin(),z.end(),v)-z.begin();
        CHECK(1158,c!=d && c<m && d<m);
        bool back=c>d;
        if(back) swap(c,d);
        CHECK(1159,d>=c+2 || c==0 || d==m-1);
        Path p;
        for(int i=c;i>=0;i-=2) p.push_back(z[i]);
        for(int i=1-c%2;i<c;i+=2) p.push_back(z[i]);
        CHECK(1163,len(p)==c+1 && p.back()==z[max(c-1,0)]);
        if(d>=c+2) {
            HIT("6.1.gap");
            append(p,part(z,c+1,d));
        } else if(m==2) HIT("6.1.two");
        else if(c==0) HIT("6.1.left");
        else {CHECK(1167,d==m-1 && c>0); HIT("6.1.right");}
        int j=len(p);
        for(int i=d+1;i<m;i+=2) p.push_back(z[i]);
        for(int i=m-1-(m-1-d)%2;i>=d;i-=2) p.push_back(z[i]);
        CHECK(1165,p[j]==z[min(m-1,d+1)]);
        if(d==c+1) CHECK(1167,edge(p[j-1],p[j]));
        if(back) p=rev(p);
        support(p,z,u,v,1168);
        return Family(move(p));
    }

    // 6.2. G_{>=t} becomes G_{<=a_i-t} in the complemented frame.
    const Family& bracket(View& view0,int u,int v,bool upper) {
        View& b=upper?change(view0,I,true):view0;
        const Frame& f=b.f;
        uint64_t code=2*key(f,u,v)+upper;
        auto it=brackets.find(code);
        if(it!=brackets.end()) {HIT("6.2.reuse"); return it->second;}
        int t=b[u][0];
        CHECK(1173,b[v][0]==t && t==(upper?f.a[0]-view0[u][0]:view0[u][0]));
        Family z;
        if(t>0) {
            HIT(upper?"6.2.upper.induct":"6.2.lower.induct");
            CHECK(1179,u!=v && b[u][1]!=b[v][1] && b[u][2]!=b[v][2]);
            Frame g=t==b.top()?f:cut(f,0,0,t,1180);
            CHECK(1180,g.lo()==0 && g.hi()==t && row(g,t)==b.row(t));
            z=extreme(g,u,v);
        } else {
            auto& r=b.row(0);
            CHECK(1175,minmax(u,v)==minmax(r.front(),r.back()) && (u!=v || len(r)==1));
            if(u==v) HIT(upper?"6.2.upper.point":"6.2.lower.point");
            else HIT(upper?"6.2.upper.row":"6.2.lower.row");
            z=Family(u==r.front()?r:rev(r));
        }
        Path expected;
        for(int j=0;j<=t;j++) append(expected,b.row(j));
        support(z.p,expected,u,v,1182);
        return brackets.emplace(code,move(z)).first->second;
    }

    struct Obstacle {int which; View* b; int u,v;};
    using Choices=vector<Family>;
    // Test the literal statement of W2 independently of the walk.
    bool w2(View& b,int u,int v) {
        if(b[v][0]!=b[u][0]+1) return false;
        for(bool comp:{false,true}) for(X p:{I,JK}) {
            View& h=change(b,p,comp);
            int r=h.f.s,k=h.f.a[2];
            if(h.f.a[1]==r && h[comp?v:u]==X{0,r-k,k}
               && h[comp?u:v]==X{1,r-1,0}) return true;
        }
        return false;
    }

    Family traverse(View& b,int u,int v,int side,bool modify) {
        int t=b[u][0], last=b[v][0], next=t+1;
        auto& low=b.row(t);
        int p=endpt(low,side);
        CHECK(1210,u!=p || len(low)==1);
        Family z=bracket(b,u,p,false);
        if(modify) {
            auto& r=b.row(next); auto& q=b.row(next+1);
            auto& seq=b.strips[next];
            CHECK(1225,next+1<last && len(r)>=2 && len(q)>=2 && len(seq)>=5);
            int c=endpt(r,side),d=endpt(q,1-side);
            CHECK(1226,edge(p,c) && edge(endpt(r,1-side),d));
            CHECK(1229,(c==endpt(seq,side) || c==seq[side?len(seq)-2:1]) &&
                       (d==endpt(seq,1-side) || d==seq[side?1:len(seq)-2]));
            if(side) {
                // Revised line 1231 explicitly reads the strip backwards.
                // Check equality with reversing the path for (d,c).
                Family reversed=strip(rev(seq),c,d);
                CHECK(1229,reversed.p==rev(strip(seq,d,c).p));
                HIT("6.3.reverse.crosscheck");
                z.join(reversed);
            } else z.join(strip(seq,c,d));
            side=1-side; next+=2;
        }
        for(int j=next;j<last;j++) {
            auto& r=b.row(j);
            CHECK(1207,edge(z.p.back(),endpt(r,side)));
            if(side) z.p.insert(z.p.end(),r.rbegin(),r.rend());
            else append(z.p,r);
            side=1-side;
        }
        int q=endpt(b.row(last),side);
        CHECK(1209,edge(z.p.back(),q));
        CHECK(1211,v!=q || len(b.row(last))==1);
        if(modify) CHECK(1232,q!=v);
        z.join(bracket(b,q,v,true));
        return z;
    }

    Choices walk(View& b,int u,int v) {
        int t=b[u][0],h=b[v][0],gap=h-t;
        CHECK(1197,least(a)>=2 && gap>0 && !b.spoils(u) && !b.spoils(v));
        auto& r=b.row(t); auto& q=b.row(h);
        bool W1=gap==2 && len(r)>=2 && len(q)>=2 &&
            ((u==r.front() && v==q.front()) || (u==r.back() && v==q.back()));
        bool W2=w2(b,u,v);
        bool badP[2],badQ[2];
        Choices out;
        for(int side:{0,1}) {
            int p=endpt(r,side), x=endpt(q,side^((gap-1)%2));
            badP[side]=p==u && len(r)>1; badQ[side]=x==v && len(q)>1;
            if(badP[side] || badQ[side]) {
                if(badP[side] && badQ[side]) HIT("6.3.side.both");
                else HIT(badP[side]?"6.3.side.p":"6.3.side.q");
                continue;
            }
            if(all || out.empty()) {
                HIT(side?"6.3.side.last":"6.3.side.first");
                out.push_back(traverse(b,u,v,side,false));
            }
        }
        if(!out.empty()) {
            CHECK(1212,!W1 && !W2);
            HIT("6.3.ordinary");
            return out;
        }
        CHECK(1218,len(r)>=2 && len(q)>=2 && badP[0]!=badP[1] && badQ[0]!=badQ[1]);
        CHECK(1219,badP[0]==badQ[1] && !b.inner(u) && !b.inner(v));
        int leave=badP[0]?1:0;
        CHECK(1220,endpt(q,leave^((gap-1)%2))==v);
        CHECK(1222,((u==r.front())==(v==q.front()))==(gap%2==0));
        if(gap>=3) {
            HIT("6.3.change");
            CHECK(1224,!W1 && !W2);
            return {traverse(b,u,v,leave,true)};
        }
        View& f=(u==r.front()?b:change(b,JK));
        CHECK(1236,u==f.row(t).front());
        if(gap==2) {
            HIT("6.3.W1");
            CHECK(1234,W1 && !W2 && v==f.row(h).front());
            throw Obstacle{1,&f,u,v};
        }
        CHECK(1237,gap==1 && !W1 && v==f.row(h).back());
        if(t && h<f.top()) {
            HIT("6.3.one.internal");
            int l=f.f.left(t), x=f.row(t)[1], y=id(f.f,{h,l,f.f.s-h-l},1239);
            CHECK(1238,f[x][1]==l+1 && edge(x,y));
            CHECK(1239,f.f.left(h)<=l && l<=f.f.right(t)-1 && f.f.right(t)-1<=f.f.right(h));
            CHECK(1243,l<f.f.right(h) && y!=v && !W2);
            Family z=bracket(f,u,x,false); z.join(bracket(f,y,v,true));
            return {move(z)};
        }
        CHECK(1245,(t==0)!=(h==f.top()));
        bool comp=t>0;
        View& g=comp?change(f,I,true):f;
        if(comp) swap(u,v);
        CHECK(1247,u==g.row(0).front() && v==g.row(1).back());
        int r0=g.f.right(0), r1=g.f.right(1);
        if(r1==r0) {
            HIT("6.3.one.extreme");
            CHECK(1250,len(g.row(1))>=2 && !W2);
            // Audit the original line 1250 separately. The revision at
            // line 1252 explicitly uses the inequality checked above.
            if(len(g.row(1))!=2) {
                HIT("text.1250");
                cout<<"NOTE 1250 "<<a<<" "<<s<<" "<<w[origU]<<" "<<w[origV]<<" "
                    <<g.f.order<<" "<<g.f.sign<<" "<<g.f.a<<" "<<g.f.s<<" "
                    <<g[u]<<" "<<g[v]<<" "<<len(g.row(1))<<"\n";
            }
            int x=g.row(0).back(), y=id(g.f,{1,r0-1,g.f.s-r0},1249);
            CHECK(1249,edge(x,y) && y!=v);
            Family z(g.row(0)); z.join(bracket(g,y,v,true));
            if(comp) z.flip();
            return {move(z)};
        }
        HIT("6.3.W2");
        CHECK(1251,r1==r0-1 && g.f.s-1<g.f.a[1] && g.f.a[1]==g.f.s && W2);
        CHECK(1252,(g[v]==X{1,g.f.s-1,0} && g[u]==X{0,g.f.s-g.f.a[2],g.f.a[2]}));
        throw Obstacle{2,&g,u,v};
    }

    Path neighbors(int p,const Path& r,int avoid,int line) {
        Path choices;
        int degree=0;
        for(int z:r) if(edge(p,z)) {
            ++degree;
            if(z!=avoid) choices.push_back(z);
        }
        CHECK(line,degree==2 && !choices.empty());
        if(!all) choices.resize(1);
        return choices;
    }

    Choices ends(View& b,int u,int v) {
        int t=b[u][0],h=b.top();
        auto& p=b.row(t);
        int L=len(p);
        CHECK(1268,least(a)>=2 && 0<t && t<h && p.front()==u && p.back()==v && L>=2);
        if(L==2) {HIT("6.4.corridor"); throw Stop{"corridor",1272};}
        Choices out;
        if(2<=t && t<=h-2) {
            HIT("6.4.a");
            auto& o=b.row(t-1); auto& q=b.row(t+1);
            auto os=neighbors(p[1],o,o.front(),1276), qs=neighbors(p[L-2],q,q.back(),1277);
            for(int x:os) for(int y:qs) {
                HIT("6.4.a.choices");
                Family z({u});
                z.join(bracket(b,o.front(),x,false));
                append(z.p,part(p,1,L-1));
                z.join(bracket(b,y,q.back(),true));
                z.p.push_back(v); out.push_back(move(z));
            }
            return out;
        }
        CHECK(1282,t==1 || t==h-1);
        bool bottom=t==1 && len(b.row(0))==L+1;
        bool top=t==h-1 && len(b.row(h))==L+1;
        if(bottom || top) {
            CHECK(1283,bottom!=top);
            View& g=bottom?b:change(b,I,true);
            auto& o=g.row(0); auto& m=g.row(1); auto& q=g.row(2);
            CHECK(1283,len(o)==L+1 && len(m)==L && m.front()==(top?v:u));
            for(int j=1;j<=h;j++)
                CHECK(1284,g.f.left(j)==g.f.left(0) && g.f.right(j)==g.f.right(0)-j);
            CHECK(1285,len(q)==L-1);
            for(int i=0;i<L;i++) CHECK(1285,edge(m[i],o[i]) && edge(m[i],o[i+1]));
            for(int i=0;i<L-1;i++) CHECK(1285,edge(q[i],m[i]) && edge(q[i],m[i+1]));
            if(L>=4) {
                HIT("6.4.b.path");
                Family z({m[0],o[0],o[1],m[1]});
                z.join(bracket(g,q.front(),q.back(),true));
                append(z.p,rev(part(m,2,L-1)));
                append(z.p,part(o,2,L+1)); z.p.push_back(m.back());
                if(top) z.flip();
                return {move(z)};
            }
            CHECK(1290,L==3 && g.f.left(0)==0 && g.f.a[2]>=g.f.s && g.f.s-1<g.f.a[1]);
            CHECK(1291,g.f.a[1]==3 && g.f.a[2]==3 && g.f.s==3 && (h==2 || h==3));
            CHECK(1292,(g[m.front()]==X{1,0,2} && g[m.back()]==X{1,2,0}));
            HIT(h==2?"6.4.b.T3minus":"6.4.b.T3");
            throw Stop{h==2?"T3minus":"T3",1292};
        }
        // If h=2 either row orientation works. Check both when requested.
        for(bool comp:{false,true}) {
            if((comp?h-t:t)!=1) continue;
            View& g=comp?change(b,I,true):b;
            bool same=g.f.right(0)==g.f.right(1), falls=g.f.left(0)==g.f.left(1)+1;
            CHECK(1295,len(g.row(0))<=L && (same || falls));
            View& swapped=change(g,JK);
            CHECK(1296,(swapped.f.right(0)==swapped.f.right(1))==falls &&
                       (swapped.f.left(0)==swapped.f.left(1)+1)==same);
            // Both initial column orders are visited by the caller.
            View& f=same?g:swapped;
            bool flip=comp!=(!same);
            auto& o=f.row(0); auto& m=f.row(1); auto& q=f.row(2);
            CHECK(1296,m.front()==(flip?v:u) && m.back()==(flip?u:v) &&
                      f.f.right(0)==f.f.right(1) && edge(o.back(),m[L-2]));
            if(h>=3 || f.f.left(2)==f.f.left(1)) {
                Path qs;
                if(h>=3) {
                    HIT("6.4.c.tall");
                    qs=neighbors(m[1],q,q.back(),1297);
                } else {
                    HIT("6.4.c.equal");
                    CHECK(1302,h==2 && len(q)<=L && edge(q.front(),m[1]));
                    qs={q.front()};
                }
                for(int x:qs) {
                    HIT("6.4.c.choices");
                    Family z({m.front()}); append(z.p,o);
                    append(z.p,rev(part(m,1,L-1)));
                    z.join(bracket(f,x,q.back(),true));
                    z.p.push_back(m.back());
                    if(flip) z.flip();
                    out.push_back(move(z));
                }
            } else {
                HIT("6.4.c.drop");
                CHECK(1303,h==2 && len(q)<=L && f.f.left(2)==f.f.left(1)-1 &&
                     f.f.left(0)==f.f.left(1)+1 && edge(o.front(),m[1]));
                CHECK(1304,f.f.right(2)==f.f.right(1)-1 && edge(q.back(),m[L-2]));
                Family z({m.back()}); append(z.p,rev(o)); append(z.p,part(m,1,L-1));
                append(z.p,rev(q)); z.p.push_back(m.front());
                if(!flip) z.flip();
                out.push_back(move(z));
            }
            if(!all) break;
        }
        CHECK(1308,!out.empty());
        return out;
    }

    Choices boundaryPair(View& b,int u,int v,bool transformed=false) {
        Frame f=b.f;
        int t=b[u][0], j=f.a[1], k=f.a[2], h=b.top();
        CHECK(1312,(least(a)>=2 && b[u]==X{t,1,k} && b[v]==X{t+2,0,k-1}));
        int mid=id(f,{t+1,0,k},1315), g=id(f,{t+1,1,k-1},1318),
            gp=id(f,{t+2,1,k-2},1318);
        CHECK(1315,f.s==t+1+k && edge(mid,u) && edge(mid,v));
        View& other=change(b,IJ);
        auto& r=other.row(0); auto& q=other.row(1);
        CHECK(1318,len(r)>=2 && len(q)>=3 && r[0]==mid && r[1]==v &&
                   q[0]==u && q[1]==g && q[2]==gp);
        Choices out;
        if(j>=3) {
            HIT("6.5.j");
            CHECK(1322,h!=t+2 || (r.back()==v && q.back()==gp));
            CHECK(1327,edge(r.back(),q.back()));
            int x=id(f,{t+1,2,k-2},1324), y=id(f,{t,2,k-1},1324);
            int witness=id(f,{t,3,k-2},1328);
            auto subgraph=cut(f,1,2,j,1329).change(IJ);
            CHECK(1330,subgraph.lo()==0 && subgraph.has(subgraph.local(w[witness])));
            Family z(part(r,1,len(r))); append(z.p,rev(part(q,2,len(q))));
            z.join(newView(subgraph,x,y));
            append(z.p,{g,mid,u}); z.flip(); out.push_back(move(z));
        }
        if(!transformed && ((k>=3 && (j<3 || all)) || (j==2 && k==2 && t==1 && h==3))) {
            HIT(k>=3?"6.5.k":"6.5.two.reflect");
            View& c=change(b,JK,true);
            int star=h-t-2;
            CHECK(1333,(c[v]==X{star,1,j} && c[u]==X{star+2,0,j-1}));
            CHECK(1334,c.f.a[1]==k && c.f.a[2]==j && (k>=3 || star==0));
            for(auto& z:boundaryPair(c,v,u,true)) {
                verify(z.p,v,u,n,1334); z.flip(); out.push_back(move(z));
            }
        }
        if(j==2 && k==2) {
            CHECK(1336,f.s==t+3 && f.s<=4 && (t==0 || t==1));
            if(t==0) {
                HIT("6.5.two.zero");
                CHECK(1337,len(change(b,KIJ).row(2))==2 && b[u][2]==2 && b[mid][2]==2);
                Frame small=cut(f,2,0,1,1338).change(KIJ);
                int witness=id(f,{2,1,0},1338);
                CHECK(1339,small.has(small.local(w[witness])) && small.hi()==1);
                Family z({u,mid}); z.join(newView(small,g,v));
                out.push_back(move(z));
            } else {
                CHECK(1339,f.s==4 && (h==3 || h==4));
                if(h==4) {
                    HIT("6.5.two.Q2");
                    CHECK(1341,(b[u]==X{1,1,2} && b[v]==X{3,0,1}));
                    throw Stop{"Q2",1341};
                }
            }
        }
        CHECK(1341,!out.empty());
        return out;
    }

    Choices capacityOne(View& b,int u,int v) {
        CHECK(1349,b.top()==1);
        const Path& z=b.strips[0];
        CHECK(1350,len(z)==n);
        int c=find(z.begin(),z.end(),u)-z.begin(),d=find(z.begin(),z.end(),v)-z.begin();
        if(c>d) swap(c,d);
        if(d>=c+2 || c==0 || d==n-1) {
            HIT("6.4thm.one.strip");
            return {strip(z,u,v)};
        }
        CHECK(1351,c>0 && d==c+1 && d<n-1);
        X x=b[z[c]], y=b[z[d]], l=b[z[c-1]], r=b[z[d+1]];
        int i;
        if(x[0]==0) {
            HIT("6.4thm.one.j");
            CHECK(1352,y[0]==1 && x[1]==y[1]);
            CHECK(1353,l[0]==1 && l[1]==x[1]-1 && r[0]==0 && r[1]==x[1]+1);
            i=1;
        } else {
            HIT("6.4thm.one.k");
            CHECK(1354,x[0]==1 && y[0]==0 && y[1]==x[1]+1 && x[2]==y[2]);
            i=2;
        }
        View& h=change(b,i==1?IJ:KIJ);
        auto& corridor=h.row(x[i]);
        CHECK(1355,min(l[i],r[i])<x[i] && max(l[i],r[i])>x[i]);
        CHECK(1355,!h.extreme(x[i]) && len(corridor)==2 &&
              minmax(corridor[0],corridor[1])==minmax(u,v));
        throw Stop{"corridor",1355};
    }

    Choices caseTwo(View& b,int u,int v) {
        try {
            auto z=walk(b,u,v);
            HIT("6.4thm.2.walk");
            return z;
        } catch(Obstacle ex) {
            View& g=*ex.b;
            bool flip=ex.u==v;
            CHECK(1377,(flip && ex.v==u) || (!flip && ex.u==u && ex.v==v));
            u=ex.u; v=ex.v;
            Choices out;
            if(ex.which==1) {
                HIT("6.4thm.2.W1");
                int t=g[u][0],k=g.f.a[2];
                CHECK(1380,g[u][1]!=g[v][1] && g[u][2]!=g[v][2]);
                CHECK(1381,g.f.left(t+2)==g.f.left(t)-1 && g.f.left(t)==1 &&
                          g.f.left(t+1)==0 && g.f.left(t+2)==0);
                CHECK(1382,(g[u]==X{t,1,k} && g[v]==X{t+2,0,k-1}));
                out=boundaryPair(g,u,v);
            } else {
                HIT("6.4thm.2.W2");
                int r=g.f.s,k=g.f.a[2];
                CHECK(1384,(ex.which==2 && g.f.a[1]==r && g[u]==X{0,r-k,k} && g[v]==X{1,r-1,0}));
                View& j=change(g,IJ);
                int t=j[u][0], h=j[v][0];
                CHECK(1386,t<h && j.row(t).front()==u && j.row(h).back()==v);
                int x=id(g.f,{0,r-1,1},1387), y=id(g.f,{1,r-k,k-1},1388);
                CHECK(1388,j[x][0]==h && x!=v && j[y][0]==t && y!=u &&
                      len(j.row(t))>=2 && len(j.row(h))>=2);
                try {
                    out=walk(j,u,v);
                    HIT("6.4thm.2.W2.walk");
                } catch(Obstacle again) {
                    CHECK(1389,again.which==2 && h-t==1 && k==2);
                    CHECK(1390,!j.extreme(h) && j.extreme(t) && t==0);
                    CHECK(1391,(r==2 && a==X{2,2,2} && g[u]==X{0,0,2} && g[v]==X{1,1,0}));
                    HIT("6.4thm.2.W2.T2");
                    throw Stop{"T2",1392};
                }
            }
            if(flip) for(auto& z:out) z.flip();
            return out;
        }
    }

    // The view is supplied by the case split in pairCheck. This
    // construction receives no information from the blocked-pair test.
    Choices theorem(View& b,int x,int y,int same,bool common,bool endsCase) {
        int u=x,v=y;
        bool one=least(a)==1;
        Choices result;
        if(one) result=capacityOne(b,u,v);
        else if(common) {
            HIT("6.4thm.common");
            result={extreme(b.f,u,v)};
        } else if(endsCase) {
            HIT("6.4thm.1.ends");
            CHECK(1368,!b.extreme(b[u][0]) && !b.inner(u) && !b.inner(v));
            if(b[u][1]>b[v][1]) swap(u,v);
            result=ends(b,u,v);
        } else {
            CHECK(1371,!b.spoils(u) && !b.spoils(v) && b[u][0]!=b[v][0]);
            if(b[u][0]>b[v][0]) swap(u,v);
            if(same>=0) {
                HIT("6.4thm.1.walk");
                CHECK(1370,!boundary[u] || !boundary[v]);
                CHECK(1373,b.inner(u) || b.inner(v));
                try {result=walk(b,u,v);}
                catch(Obstacle&) {fail(1373,__LINE__,"W1/W2 in Case 1");}
            } else {
                result=caseTwo(b,u,v);
            }
        }
        CHECK(1392,!result.empty());
        if(u!=x) for(auto& z:result) z.flip();
        return result;
    }

    // Compare every root outcome, including each admissible view, to
    // Definitions 2.4-2.6 *after* running the proof.
    void pairCheck(int x,int y) {
        origU=x; origV=y; phase="Thm1.3";
        CHECK(1346,x<y && normal);
        auto it=oracle.find({x,y});
        bool blocked=it!=oracle.end();
        HIT("pairs");
        int same=-1;
        for(int i:I) if(w[x][i]==w[y][i]) {CHECK(1367,same<0); same=i;}
        bool common=same>=0 && (w[x][same]==0 || w[x][same]==a[same]);
        bool one=least(a)==1, endsCase=same>=0 && boundary[x] && boundary[y];
        int eligible=7 & ~(spoiled[x]|spoiled[y]);
        if(same>=0) eligible &= ~(1<<same);
        bool did=false,joined=false,stopped=false;
        for(int k=0;k<6;k++) {
            View& b=views[k]; currentOrder=b.f.order;
            int i=b.f.order[0],u=x,v=y;
            bool ok=one?a[i]==1:(common || endsCase)?i==same:bool(eligible&(1<<i));
            if(!ok) {
                // Direct tests of Lemma 6.3 on its remaining domain, e.g.
                // boundary pairs sent to 6.4 by the theorem, not the walk.
                if(all && !one && (eligible&(1<<i))) {
                    phase="direct 6.3";
                    if(b[u][0]>b[v][0]) swap(u,v);
                    HIT("direct.6.3");
                    try {
                        for(auto& z:walk(b,u,v)) {
                            full(z,u,v,1198);
                            direct=plusCount(direct,z.ways);
                            CHECK(1198,!blocked);
                            HIT("direct.6.3.paths");
                        }
                    } catch(Obstacle ex) {
                        HIT(ex.which==1?"direct.6.3.W1":"direct.6.3.W2");
                    }
                    phase="Thm1.3";
                }
                continue;
            }
            if(did && !all) break;
            did=true;
            try {
                auto result=theorem(b,x,y,same,common,endsCase);
                for(auto& z:result) {
                    full(z,x,y,1392);
                    HIT("paths");
                    scripts=plusCount(scripts,z.ways);
                    joined=true;
                    CHECK(1395,!blocked);
                }
            } catch(Stop stop) {
                CHECK(stop.line,blocked && it->second==stop.kind);
                stopped=true; HIT("stops");
            }
        }
        CHECK(1376,did && joined!=stopped && joined==!blocked);
        if(joined) HIT("joined");
        else HIT("blocked."+it->second);
    }
    // Additional standalone tests, counted separately from the theorem.
    // On a nonsingleton row use every qualified pair in the tested set.
    // The whole-box calls also exercise 3.2 directly on capacity-one graphs.
    void direct62(int u,int v) {
        origU=u; origV=v;
        for(int i=0;i<6;i++) {
            View& b=views[i]; currentOrder=b.f.order;
            int t=b[u][0];
            if(t!=b[v][0]) continue;
            auto& r=b.row(t);
            for(bool upper:{false,true}) {
                int span=upper?b.top()-t:t;
                if(!span && minmax(u,v)!=minmax(r.front(),r.back())) continue;
                const Family& z=bracket(b,u,v,upper);
                z.checkSlots();
                if(span==b.top()) {
                    verify(z.p,u,v,n,1182);
                    CHECK(754,!oracle.count({u,v}));
                    HIT("direct.3.2");
                }
                HIT("direct.6.2");
            }
        }
    }
    void run(bool standalone) {
        HIT("graphs");
        if(standalone) {
            CHECK(1137,normal);
            phase="direct 6.2";
            for(int i=0;i<6;i++) {
                View& b=views[i]; currentOrder=b.f.order;
                for(int t:{0,b.top()}) if(len(b.row(t))==1) {
                    int u=b.row(t).front(); origU=origV=u;
                    const Family& z=bracket(b,u,u,t!=0);
                    CHECK(1175,z.p==Path{u});
                    HIT("direct.6.2");
                }
            }
            if(!sample.empty()) {
                for(auto [u,v]:sample) direct62(u,v);
            } else {
                for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) direct62(u,v);
            }
            return;
        }
        section3();
        if(!normal) return;
        if(!sample.empty()) {
            CHECK(1346,sample.size()==40);
            for(auto [u,v]:sample) pairCheck(u,v);
        } else {
            for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) pairCheck(u,v);
        }
    }
};

int main(int argc,char** argv) {
    ios::sync_with_stdio(false);
    string mode=argv[1];
    all=mode!="fixed";
    expand=argc>2 && string(argv[2])=="expand";
    int n,norm,m,sampleSize;
    try {
        if(mode=="strips") {
            // Prefixes of a 45-term strip are strips, including M=2.
            // With capacities <=22 both adjacent rows cannot have length
            // 23, since each such row needs s-t=22.
            origA={1,22,22}; origS=22; phase="direct 6.1";
            Graph g(origA,origS,45,true);
            for(int m=2;m<=45;m++) {
                Path z=part(g.views[0].strips[0],0,m);
                for(int c=0;c<m;c++) for(int d=c+1;d<m;d++) {
                    if(d==c+1 && c && d<m-1) continue;
                    origU=z[c]; origV=z[d];
                    auto a=g.strip(z,origU,origV), b=g.strip(z,origV,origU);
                    CHECK(1159,a.p==rev(b.p));
                    HIT("direct.6.1.pairs");
                }
            }
        }
        while(cin>>origA[0]>>origA[1]>>origA[2]>>origS>>n>>norm>>m>>sampleSize) {
            phase="rows"; origU=origV=-1;
            CHECK(354,least(origA)>0 && *max_element(origA.begin(),origA.end())<=22);
            Graph g(origA,origS,n,norm);
            for(int i=0;i<m;i++) {
                int u,v; string name; cin>>u>>v>>name;
                g.oracle[{u,v}]=name;
            }
            for(int i=0;i<sampleSize;i++) {
                int u,v; cin>>u>>v;
                g.sample.emplace_back(u,v);
            }
            CHECK(357,bool(cin));
            g.run(mode=="sides");
        }
        CHECK(357,cin.eof());
        for(auto [name,value]:countCase) cout<<name<<" "<<value<<"\n";
        cout<<"path_combinations "<<decimal(scripts)<<"\ncycle_combinations "<<decimal(cycles)
            <<"\nnon_combinations "<<decimal(nonpaths)<<"\ndirect_combinations "<<decimal(direct)<<"\n";
    } catch(exception& e) {
        cerr<<origA<<" s="<<origS<<" "<<phase<<" "<<origU<<" "<<origV<<" "<<e.what()<<"\n";
        return 2;
    }
}
"""



def run_batch(exe, batch, mode, expand=False):
    """Each launcher thread waits for exactly one single-threaded worker."""
    text = "".join(x[2] + "\n" for x in batch)
    cmd = [exe, mode, "expand" if expand else "dag"]
    proc = subprocess.run(cmd, input=text, text=True, capture_output=True)
    if proc.returncode or proc.stderr:
        raise RuntimeError(f"{mode} worker exited {proc.returncode}\n{proc.stderr}")
    counts, notes = Counter(), []
    for line in proc.stdout.splitlines():
        if line.startswith("NOTE "):
            notes.append(line)
        else:
            k, v = line.split()
            counts[k] += int(v)
    assert len(notes) == counts["text.1250"]
    assert counts["graphs"] == len(batch)
    if mode in ("sides", "strips"):
        return counts, notes
    assert counts["pairs"] == sum(x[1] for x in batch)
    assert counts["pairs"] == counts["joined"] + sum(
        val for k, val in counts.items() if k.startswith("blocked."))
    if mode == "fixed":
        assert counts["joined"] == counts["paths"] == counts["path_combinations"]
        assert counts["cycle_combinations"] == len(batch)
        assert counts["non.paths"] == counts["non.pairs"] == counts["non_combinations"]
    if expand:
        assert counts["extra.expanded"] == (
            counts["path_combinations"] - counts["paths"]
            + counts["cycle_combinations"] - counts["3.3.first"] - counts["3.3.last"]
            + counts["non_combinations"] - counts["non.paths"]
            + counts["direct_combinations"] - counts["direct.6.3.paths"])
    return counts, notes


def sweep(args):
    if not __debug__:
        raise ValueError("Python assertions must be enabled")
    started = time.monotonic()
    DATA.mkdir(exist_ok=True)
    out = DATA / args.name
    out.mkdir(exist_ok=True)
    mem = 4 * 1024**3
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = min(x for x in (mem, soft, hard) if x != resource.RLIM_INFINITY)
    resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
    # The paper's hash is recorded when the research repository's layout is present; the companion
    # repository ships this program without the manuscript (2026-12-28).
    paper_path = HERE.parent / "paper" / "PAPER.md"
    paper = sha256(paper_path.read_bytes()).hexdigest() if paper_path.exists() else None
    if paper is not None and paper not in (SOURCE, REVISED):
        print("Warning: paper changed. Line numbers refer to", SOURCE, flush=True)
    results = {"paper": paper, "source": SOURCE, "seed": args.seed, "limit": args.limit,
               "graph": args.graph, "workers": args.workers, "expand": args.expand,
               "program": sha256(Path(__file__).read_bytes()).hexdigest(), "counts": {}}
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        exe = Path(tmp)/"verify"
        subprocess.run(["g++", "-std=c++17", "-Wall", "-Wextra", "-O3", "-x", "c++",
                        "-", "-o", exe], text=True, input=ENGINE, check=True)
        tasks = defaultdict(list)
        if args.graph:
            i, j, k, r = map(int, args.graph.split(","))
            assert 1 <= min(i,j,k) <= max(i,j,k) <= 22 and 0 < r < i+j+k
            graphs = [((i,j,k), r)]
        else:
            graphs = presentations(args.limit)
        with (out/"instances.txt").open("w") as records:
            for a, s in graphs:
                task = instance(a, s, args.seed)
                tasks[task[0]].append(task)
                print(task[2], file=records)
        print("Graphs", {k: len(v) for k,v in tasks.items()}, flush=True)
        with (out/"notes.txt").open("w") as notes, ThreadPoolExecutor(args.workers) as pool:
            print("# pass bucket NOTE line a s u v local_order(0-based) sign local_a local_s"
                  " local_u local_v row_size", file=notes)
            for mode in ("fixed", "all"):
                for bucket in ("small", "medium", "sample", "non"):
                    jobs = tasks[bucket]
                    if not jobs:
                        continue
                    expand = args.expand or bucket in ("small", "non")
                    step = 32 if bucket == "sample" else 16
                    # Round-robin batches mix heavy and light presentations.
                    batches = (len(jobs)+step-1)//step
                    futures = [pool.submit(run_batch, exe, jobs[j::batches], mode, expand)
                               for j in range(batches)]
                    agg = Counter()
                    for j, f in enumerate(futures, 1):
                        values, warnings = f.result()
                        agg.update(values)
                        for warning in warnings:
                            print(mode, bucket, warning, file=notes)
                        if j == batches or j % 100 == 0:
                            elapsed = time.monotonic()-started
                            print(f"{elapsed:7.1f}s {mode} {bucket} {j}/{batches}",
                                  agg['graphs'], "graphs", agg['pairs'], "pairs",
                                  agg["paths"], "theorem paths", agg["path_combinations"],
                                  "combinations", flush=True)
                    if mode == "all":
                        fixed = results["counts"]["fixed"][bucket]
                        for key in ("graphs", "pairs", "joined", "non.pairs", "blocked.corridor",
                                    "blocked.T2", "blocked.Q2", "blocked.T3minus", "blocked.T3"):
                            assert fixed.get(key, 0) == agg[key], (bucket, key)
                    notes.flush()
                    results["counts"].setdefault(mode, {})[bucket] = dict(agg)
                    results["seconds"] = time.monotonic()-started
                    (out/"counts.json").write_text(json.dumps(results, sort_keys=True, indent=2)+"\n")
            results["strips"] = dict(run_batch(exe, [], "strips")[0])
            normalized = [job for group, jobs in tasks.items() if group != "non" for job in jobs]
            batches = (len(normalized)+31)//32
            sides = Counter()
            for f in [pool.submit(run_batch, exe, normalized[j::batches], "sides")
                      for j in range(batches)]:
                sides.update(f.result()[0])
            results["sides"] = dict(sides)
            results["seconds"] = time.monotonic()-started
            (out/"counts.json").write_text(json.dumps(results, sort_keys=True, indent=2)+"\n")
    print("Complete", out, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=22, choices=range(1,23))
    parser.add_argument("--graph", help="one ordered a1,a2,a3,s (sample 40 for max(a)>12)")
    parser.add_argument("--seed", type=int, default=20261227)
    parser.add_argument("--workers", type=int, choices=range(1,9), default=8)
    parser.add_argument("--name", default="check_v6_sections_3_6",
                        help="output subdirectory in compute/data")
    parser.add_argument("--expand", action="store_true",
                        help="also flatten every recursive product above 8 (can be enormous)")
    options = parser.parse_args()
    if Path(options.name).name != options.name or options.name in ("", ".."):
        parser.error("use a simple output directory name")
    try:
        sweep(options)
    except Exception as exc:
        dest = DATA/options.name
        dest.mkdir(exist_ok=True, parents=True)
        (dest/"failure.txt").write_text(repr(exc)+"\n")
        raise
