---
title: "An explicit cycle tower for bounded-composition graphs"
subtitle: "A companion note to *Hamilton paths with prescribed ends and Hamilton cycles in bounded-composition graphs*"
author:
  - "Jeffrey S. Baggett"
date: "Draft, December 27, 2026; not for circulation"
header-includes:
  - \usepackage{tikz}
  - \usetikzlibrary{arrows.meta}
  - \usetikzlibrary{decorations.pathreplacing}
---

The paper proves Theorem 1.1 with three bins by joining two neighbors in an extreme row by a
Hamilton path (Corollary 3.3), and with four or more bins by closing a Hamilton path between the
ends of an edge (Section 4.4). Neither proof writes the cycles down. This note gives a second proof
of Theorem 1.1 that does: it builds a Hamilton cycle on every proper level of a box at once, and
adds the bins one at a time. It was our first proof of Theorem 1.1. The paper does not use it, and
it is published only here, with the formal proof `finalCycleTheorem`, which follows it and uses
Lean's three standard axioms only (the table at the end compares the two).

From the paper we use the following: the definitions and facts (2.1)–(2.9) of Section 2, proper
sums and proper three-bin graphs, and the convention that a cycle has at least three vertices
(Section 2); the views and rows, the first and the last row, extreme and internal rows, the first
and last vertices of a row, inner vertices, horizontal edges, rungs, gaps and end rungs
(Section 2.1); the facts (R1) to (R4) of Lemma 2.2; and Lemma 2.1 (a proper graph with at least
three bins contains a triangle). Everything else is defined here. The theorem is the paper's
Theorem 1.1.

**Theorem 1.1.** *If $d\ge3$ and $s$ is proper, then $\Gamma(a,s)$ has a Hamilton cycle.* The sections of this note are T1 and T2,
and its results and equations are numbered within them.

The construction is an induction on the number of bins, and it treats all levels $W(a,r)$ of a box at
once. Appending a bin cuts each level of the enlarged box into *slabs*, one for each value of the
new coordinate, and the slab in which the new coordinate equals $h$ is a copy of the old level
$r-h$. A single new level therefore draws on many old levels. So we build a Hamilton cycle on every
level together, and on each cycle we keep two edges, its *ports*, at which the copies in
neighboring slabs can be joined. Section T1 does this for three bins and Section T2 appends a
bin.

# T1. Compatible cycles with three bins

*Three ways to change a cycle.* Suppose two vertex-disjoint cycles contain edges $xz$ and $x'z'$,
with $x$ adjacent to $x'$ and $z$ to $z'$. The *switch* deletes $xz$ and $x'z'$ and inserts $xx'$
and $zz'$; the result is a single cycle through the vertices of both. To insert a vertex $w$ as an
*ear* at an edge $xz$ of a cycle, where $w$ is adjacent to $x$ and to $z$ and not on the cycle, is to
replace $xz$ by the path $x,w,z$. In a view of a three-bin graph, a *lozenge* is a $4$-cycle made
of a horizontal edge of $R_t$, a horizontal edge of $R_{t+1}$ and two rungs.

*Perimeter edges.* A *perimeter edge* is an edge whose two ends share a coordinate equal to zero
or to its capacity; in a drawing of a proper three-bin graph these are the edges along its
boundary. In any view, both end rungs of every gap are perimeter edges. By (2.5) the first vertex
$(t,\ell_t)$ of $R_t$ has $y=0$ when $\ell_t=0$, and its third coordinate equals $a_k$ when
$\ell_t>0$. By (2.7), $\ell_{t+1}$ is $\ell_t$ or $\ell_t-1$. If $\ell_t$ and $\ell_{t+1}$ are both
zero, or both positive, the first vertices of $R_t$ and $R_{t+1}$ share $y=0$ or a third
coordinate equal to $a_k$. Otherwise $\ell_t=1$ and $\ell_{t+1}=0$, and both first vertices have
third coordinate $s-t-1=a_k$. The argument for the last vertices is the same, with $r_t$ in place
of $\ell_t$. The two end rungs of a gap are distinct: if both of its rows were single vertices, both
would be extreme rows by (R3), so the view would have only these two rows and the graph two
vertices, against Lemma 2.1. So every proper level of a three-bin box has at least two perimeter
edges.

*Compatibility and towers.* For vertices on consecutive levels of one box, write $x\lessdot x'$
when $x'=x+e_i$ for some $i$. An edge $xz$ on level $r$ and an edge $x'z'$ on level $r+1$ are
*compatible* if their ends can be named so that

$$
 x\lessdot x',\qquad z\lessdot z'.
 \tag{T1.1}
$$

Compatible edges are used to join cycles. Section T2 places copies of consecutive levels side by
side, in such a way that the copies of $x$ and $x'$ are adjacent whenever $x\lessdot x'$, and two
cycles that contain compatible edges are then joined by a switch.

A *cycle tower* for a capacity vector $a$ with $d\ge3$ consists of a Hamilton cycle $Z_r$ of
$\Gamma(a,r)$ for every proper $r$, together with two distinct edges $f_r^-,f_r^+\in E(Z_r)$, the
*lower port* and the *upper port* of $Z_r$, such that $f_r^+$ is compatible with $f_{r+1}^-$ for
$0<r<A-1$. A port is named for the neighboring level it faces: the lower port pairs with level
$r-1$ and the upper port with level $r+1$. With three bins, we choose the ports among the perimeter
edges.

**Lemma T1.1 (perimeter continuation).** *Let $a$ have three bins and let $1\le r\le A-2$. Every
perimeter edge of $\Gamma(a,r)$ has a compatible perimeter edge in $\Gamma(a,r+1)$.*

*Proof.* Let $k$ be a bin in which the two ends of the edge share a coordinate
$\gamma\in\{0,a_k\}$, and let $i$ and $j$ be the other two bins, named in either order. Writing
the coordinates in the order $(i,j,k)$, the ends are

$$
 x=(\alpha+1,\beta,\gamma),\qquad
 z=(\alpha,\beta+1,\gamma).
 \tag{T1.2}
$$

If $\alpha+1<a_i$, add $e_i$ to both ends. If instead $\beta+1<a_j$, add $e_j$ to both ends. In
either case the new edge has the same value $\gamma$ in bin $k$, so it is a perimeter edge, and it
is compatible with the old one.

In the remaining case $\alpha=a_i-1$ and $\beta=a_j-1$. Then $\gamma=0$, since $\gamma=a_k$ would
put the edge at level $A-1$. Use

$$
 x+e_j=(a_i,a_j,0),\qquad
 z+e_k=(a_i-1,a_j,1).
 \tag{T1.3}
$$

These two vertices are adjacent and both have the value $a_j$ in bin $j$, so they span a perimeter
edge, and the two additions give compatibility. $\blacksquare$

We choose the ports of a three-bin tower first, level by level, and then build each cycle $Z_r$
through its two ports by Lemma T1.2 below. Each level $r$ with $0<r<A$ has at least two
perimeter edges. Choose any perimeter edge at level $1$ as $f_1^-$. For $r=1,\ldots,A-2$ in turn,
choose a perimeter edge $f_r^+$ of level $r$ different from $f_r^-$, and let $f_{r+1}^-$ be the
compatible perimeter edge that Lemma T1.1 gives. Finally choose a perimeter edge $f_{A-1}^+$
different from $f_{A-1}^-$.

**Lemma T1.2 (two prescribed perimeter edges).** *If $\Gamma(a,s)$ is a proper three-bin graph, it
has a Hamilton cycle containing any two distinct prescribed perimeter edges.*

*Proof.* Each prescribed edge fixes a coordinate, and there are three coordinates, so we can
choose a view $(i,j,k)$ whose row coordinate $i$ is fixed along neither prescribed edge. We work
with the rows $R_{t_0},\ldots,R_{t_1}$ of this view and write $(t,y)$ for the vertex $(t,y,s-t-y)$
of $R_t$. By (R1) and (R3) there are at least two rows, and every internal row has at least two
vertices.

*The prescribed edges are end rungs.* A prescribed edge changes $x_i$, so it is a rung, and along
it either $y$ or the third coordinate $s-t-y$ stays at zero or at its capacity. By (2.5), a vertex
of $R_t$ with $y=0$ or $s-t-y=a_k$ is the first vertex of its row, and one with $y=a_j$ or
$s-t-y=0$ is the last. So the prescribed edge joins the first vertices, or the last vertices, of
two consecutive rows: it is an end rung.

*The plan.* We cut the rows into *blocks* of two or three consecutive rows, build a cycle through
the vertices of each block, its *block cycle*, and join the block cycles of neighboring blocks by
switches. Figure \ref{fig:tower-moves} shows the three steps.

*Two rows.* Traverse one row from its first vertex to its last, cross by the end rung that joins
the last vertices, traverse the other row back to its first vertex, and return by the end rung
that joins the first vertices. If one of the rows is a single vertex, the other has exactly two,
and the cycle is a triangle: the other row has at most two vertices by (2.7), and it has at least
two, by (R3) when it is internal, and otherwise because the view then has only these two rows and
the graph has at least three vertices (Lemma 2.1).

*Three rows.* Let the rows be $R_{t-1}$, $R_t$, $R_{t+1}$, with *outer rows* $R_{t-1}$ and
$R_{t+1}$. Traverse $R_{t-1}$ from its first vertex to its last, go up the two end rungs that join
the last vertices, traverse $R_{t+1}$ back to its first vertex, and return down the two end rungs
that join the first vertices. The middle row is internal, so its first and last vertices differ
(R3), and this is a cycle. It contains all four end rungs and misses only the inner vertices of
$R_t$. By (R4), with (2.8) and (2.9), an inner vertex $(t,y)$ is adjacent to $(t+1,y-1)$ and $(t+1,y)$, and to
$(t-1,y)$ and $(t-1,y+1)$, which are consecutive vertices of their rows. So $(t,y)$ can be inserted
as an ear at the horizontal edge from $(t-1,y)$ to $(t-1,y+1)$ of $R_{t-1}$, or at the edge from
$(t+1,y-1)$ to $(t+1,y)$ of $R_{t+1}$, and distinct inner vertices use distinct edges. We use a
block of three rows only when one of its outer rows is an extreme row of the view, and we insert
all the ears into that row, or, if both outer rows are extreme, all of them into one of the two. The other outer row keeps
all of its horizontal edges.

*Joining the blocks.* Let two neighboring blocks meet at the gap between $R_t$ and $R_{t+1}$. The
blocks are chosen below so that both rows are internal. So each has at least two vertices, and
neither received ears, which go only into an extreme row. The two block cycles therefore contain
all horizontal edges of both rows. The first two vertices of $R_t$ and of $R_{t+1}$ span a lozenge
that contains one end rung of the gap: the first vertices are adjacent, and so are the second
vertices, since by (2.7) these are $(t,\ell_t+1)$ and either $(t+1,\ell_t+1)$ or $(t+1,\ell_t)$. In
the same way the last two vertices of each row span a lozenge that contains the other end rung.
Choose one of the two lozenges, as described below, and apply the switch that deletes its two
horizontal edges and inserts its two rungs. A row meets at most one gap between blocks, so the
edges that a switch deletes are still present when it is applied. Applied from the lowest gap up,
each switch joins the cycle built so far to the block cycle of the next block, which is disjoint
from it, and the last switch leaves one Hamilton cycle.

*Keeping the prescribed edges.* Each block cycle contains both end rungs of every gap inside its
block, and no switch deletes a rung. At a gap between two blocks, choose the lozenge that contains
a prescribed edge, if one of them lies at this gap, and otherwise either lozenge; the switch
inserts the end rung of that lozenge. So a prescribed edge is kept unless both prescribed edges lie
at one gap between two blocks, and the blocks are chosen to avoid that.

*Choosing the blocks.* Let $n=t_1-t_0+1$ be the number of rows, call $R_{t_0}$ the first row,
$R_{t_0+1}$ the second and so on, and call the gap between rows $\nu$ and $\nu+1$ gap $\nu$. Every
choice below meets the requirements of the construction: each block has two or three rows, a block
of three has an extreme row of the view as an outer row, and the rows at a gap between two blocks
are internal. If the prescribed edges lie at different gaps, divide the rows from the first row up
into one block of three when $n$ is odd and blocks of two after it. Suppose both lie at gap $\nu$;
then gap $\nu$ must be inside a block, and we use the following blocks, listed from the first row
up.

| $n$ | $\nu$ | block sizes | gaps inside blocks |
|---|---|---|---|
| even | odd | $2,2,\ldots,2$ | the odd gaps |
| odd | odd | $2,\ldots,2,3$ | the odd gaps and gap $n-1$ |
| odd | even | $3,2,\ldots,2$ | gap $1$ and the even gaps |
| even, $n\ge6$ | even | $3,2,\ldots,2,3$ | gap $1$, gap $n-1$ and the even gaps |

The one case left is $n=4$ with both prescribed edges at gap $2$. Here we use Hamilton paths in
place of block cycles. List the vertices $(t,y)$ of the first and second rows in increasing order
of $2y+t$, where $t$ is the value of the row coordinate. The first row gives every second value
from $t_0+2\ell$ to $t_0+2r$, where $\ell$ and $r$ are its first and last column values, and by
(2.7) the second row, whose first and last column values are $\ell-1$ or $\ell$ and $r-1$ or
$r$, gives the values in between and possibly one more at either end. So consecutive entries
differ in this value by exactly one, one entry in each row, and by (2.8) and (2.9) they are
adjacent: the list is a Hamilton path of the two rows. If the list does not begin with the first
vertex of the second row, exchange its first two entries, and if it does not end with the last
vertex of the second row, exchange its last two. In each exchange the vertex that moves inward is
the first or the last vertex of the first row, and its new neighbor in the list is the vertex of
the first row beside it, $(t_0,\ell+1)$ at the start and $(t_0,r-1)$ at the end. These exist
because the second row is internal and so has at least two vertices: at the start the exchange is
needed only when the second row also begins at $\ell$, and then $\ell+1$ is at most its last value,
hence at most $r$; at the end symmetrically. When both exchanges are needed the list has at least
five entries, so they do not overlap. At the start, for instance, when the exchange is needed the
list begins

$$
 (t_0,\ell),\quad (t_0+1,\ell),\quad (t_0,\ell+1),
$$

and after the exchange it begins $(t_0+1,\ell),(t_0,\ell),(t_0,\ell+1)$, in which the second and
third entries are consecutive vertices of the first row. The result is a Hamilton path of the first
two rows from the first vertex of the second row to its last. The complement map (2.3) carries the
third and fourth rows to the second and first rows of the view of $\Gamma(a,A-s)$ and reverses the
order within each row, so the same construction gives a Hamilton path of the third and fourth rows
from the first vertex of the third row to its last. The two end rungs of gap $2$, which are the
prescribed edges, join the two paths into a Hamilton cycle. $\blacksquare$

\begin{figure}[htbp]
\centering
\input{topics/flipgraphs/compositions/paper/figures/fig_tower_moves.tex}
\caption{The three steps of the proof of Lemma T1.2, drawn in $\Gamma((3,3,3),4)$ against the
faint induced graph. (a) Two consecutive rows carry a block cycle. (b) Three rows carry a cycle
that keeps every end rung; each inner vertex of the middle row is inserted as an ear at a
horizontal edge of the outer row that is an extreme row of the view, here the lowest. (c) The
switch at a lozenge joins two block cycles: delete one horizontal edge from each of the two facing
rows (dashed) and insert the two rungs of the lozenge (heavy). This graph has four rows, so with
the prescribed edges at different gaps the proof chooses two blocks of two, as in (c); panels (a)
and (b) show the two kinds of block on rows of the same graph.}
\label{fig:tower-moves}
\end{figure}

Lemmas T1.1 and T1.2 give a cycle tower for every three-bin capacity vector: choose the ports as
described after Lemma T1.1, and let $Z_r$ be a Hamilton cycle of $\Gamma(a,r)$ through $f_r^-$ and
$f_r^+$.

# T2. Appending bins

Let the capacity vector $a$, with total capacity $A$, have a cycle tower, and append a bin of
capacity $h_{\max}$. We build a cycle tower for the enlarged box in two steps: the splice joins
the old cycles into the new ones (Lemma T2.1), and Lemma T2.3 gives the new cycles ports. Write a vertex of the enlarged box as
$(x,h)$, where $x$ is a vertex of the old box and $h$ is the new coordinate.
On level $r$ of the enlarged box, the new coordinate takes every value $h$ with

$$
 \max(0,r-A)\le h\le\min(h_{\max},r).
 \tag{T2.1}
$$

Slab $h$ of level $r$ consists of the vertices $(x,h)$ with $x$ on the old level $r-h$. When
$0<r-h<A$ it carries a copy of the cycle $Z_{r-h}$, and when $r-h$ is $0$ or $A$ it is a single
vertex. The *splice* joins these pieces as follows.

Consider two consecutive slabs $h$ and $h+1$. They are copies of the old levels $\rho+1$ and
$\rho$, where $\rho=r-h-1$. Suppose first that both old levels are proper. Name the ends of the
compatible ports $f_\rho^+=xz$ and $f_{\rho+1}^-=x'z'$ as in (T1.1). Delete the copy of $f_\rho^+$
from slab $h+1$ and the copy of $f_{\rho+1}^-$ from slab $h$, and insert the edges from $(x,h+1)$
to $(x',h)$ and from $(z,h+1)$ to $(z',h)$. These are edges of the enlarged graph, because passing
from $(x,h+1)$ to $(x',h)$ moves one ball out of the new bin. This is a switch in the sense of
Section T1. Figure \ref{fig:splice} shows it on three consecutive slabs.

\begin{figure}[htbp]
\centering
\input{topics/flipgraphs/compositions/paper/figures/fig_splice.tex}
\caption{The splice on three consecutive slabs $h$, $h+1$, $h+2$ of one level of the enlarged
box, which carry copies of the old cycles $Z_{\rho+1}$, $Z_\rho$, $Z_{\rho-1}$, where
$\rho=r-h-1$. (a) Each slab's cycle with the ports that face a neighboring slab; the ends of
compatible ports are adjacent across slabs. (b) The copies of $f_{\rho+1}^-$ and $f_\rho^+$ are
deleted and their ends joined by two edges, and likewise $f_\rho^-$ and $f_{\rho-1}^+$, which
leaves a single cycle. The drawing is schematic: each rounded curve stands for a Hamilton cycle,
and only the ports used here are marked.}
\label{fig:splice}
\end{figure}

If $\rho=0$, slab $h+1$ is the single vertex $(\mathbf 0,h+1)$, where $\mathbf 0$ is the zero
vector, and slab $h$ is a copy of old level $1$. Insert that vertex as an ear at the copy of
$f_1^-$; this is possible because $\mathbf 0\lessdot x$ for every vertex $x$ of level $1$. If
$\rho+1=A$, slab $h$ is the single vertex $(a,h)$, and we insert it as an ear at the copy of
$f_{A-1}^+$ in slab $h+1$.

**Lemma T2.1 (splice).** *The splice gives a Hamilton cycle on every proper level of the enlarged
box.*

*Proof.* Fix a proper level $r$ of the enlarged box. The old levels $r-h$ that occur form an
interval, and one of them is proper: level $r$ itself if $r<A$, and level $A-1$ otherwise. The
copies of the old cycles are vertex-disjoint and cover every vertex outside the single-vertex
slabs. Slab $h$ gives up the copy of its lower port toward slab $h+1$ and the copy of its upper port
toward slab $h-1$, and these are distinct, so every step of the splice can be carried out. Each switch joins the cycles of two consecutive slabs into one, and
each ear adds one single-vertex slab to the cycle beside it. The result is one cycle through every
vertex of the level. $\blacksquare$

We write $\hat Z_r$ for the Hamilton cycle that the splice gives on level $r$ of the enlarged box.
To append a further bin, these cycles need ports of their own. The splice deletes the copies of
the old ports, so the new ports are taken from other edges.

**Lemma T2.2 (spare edge).** *In a cycle tower, every cycle has an edge that is not one of its two
ports.*

*Proof.* A Hamilton cycle has at least three edges. $\blacksquare$

Fix on each cycle $Z_\rho$ of the given tower one such edge, and call it the *spare edge* of
$Z_\rho$. We say that an edge of the enlarged graph lies *inside a slab* when its two ends have
the same new coordinate.

**Lemma T2.3 (ports after a splice).** *Appending a bin to a cycle tower gives a cycle tower: the
cycles $\hat Z_r$ of Lemma T2.1 can be given ports.*

*Proof.* The proper levels of the enlarged box are $r=1,\ldots,A+h_{\max}-1$. For $1\le r\le A+h_{\max}-2$ we
must choose an edge $\hat f_r^+$ of $\hat Z_r$ and a compatible edge $\hat f_{r+1}^-$ of
$\hat Z_{r+1}$. We must also choose $\hat f_1^-$ and $\hat f_{A+h_{\max}-1}^+$, and the two ports of each
cycle must be distinct.

*The lowest and highest ports.* Level $1$ consists of a copy of old level $1$ and the single
vertex $(\mathbf 0,1)$, which the splice inserted as an ear. Let $\hat f_1^-$ be one of the two edges of
that ear. In the same way, let $\hat f_{A+h_{\max}-1}^+$ be one of the two edges of the ear at the single
vertex $(a,h_{\max}-1)$ of level $A+h_{\max}-1$. Neither edge lies inside a slab.

*Ports inside slabs.* Let $1\le r\le A+h_{\max}-2$. A proper old level $\rho$ appears as slab $r-\rho$ of
level $r$ and as slab $r+1-\rho$ of level $r+1$ when both slab indices lie between $0$ and $h_{\max}$,
that is, when

$$
 \rho\in
 [\max(1,r-h_{\max}+1),\min(A-1,r)].
 \tag{T2.2}
$$

Let $\rho_r$ be an old level in this interval. Then $Z_{\rho_r}$ is copied into slab $r-\rho_r$ of
level $r$ and into slab $r+1-\rho_r$ of level $r+1$. The
splice deletes only copies of ports, so the two copies of the spare edge of $Z_{\rho_r}$ are edges of
$\hat Z_r$ and $\hat Z_{r+1}$. They differ by one in the new coordinate at both ends, so they are
compatible. Taking them as $\hat f_r^+$ and $\hat f_{r+1}^-$, we say that the pair of levels
$r,r+1$ *uses* the old level $\rho_r$. If the pairs $r-1,r$ and $r,r+1$ use different old levels,
the two ports of $\hat Z_r$ lie in different slabs and are distinct.

If $h_{\max}=1$, the interval (T2.2) is the single level $r$, and consecutive pairs use the different old
levels $r-1$ and $r$.

Suppose $h_{\max}\ge2$. Now the interval (T2.2) is $\{1\}$ for $r=1$ and $\{A-1\}$ for $r=A+h_{\max}-2$, and
unequal choices in between need not exist: for $A=3$ and $h_{\max}=2$ the three intervals are $\{1\}$,
$\{1,2\}$ and $\{2\}$. We therefore treat the pair of levels $2,3$ differently. Name the ends of
the old ports $f_1^+=xz$ and $f_2^-=x'z'$ as in (T1.1). (These ports exist: a tower has at least
three bins, so $A\ge3$ and the old levels $1$ and $2$ are proper.) On level $2$ the splice inserted the edge
from $(x,1)$ to $(x',0)$, and on level $3$ it inserted the edge from $(x,2)$ to $(x',1)$. Adding
one to the new coordinate carries the first edge to the second, so they are compatible. Take them
as $\hat f_2^+$ and $\hat f_3^-$. Neither lies inside a slab, and the first is an edge of $\hat Z_2$ and the
second of $\hat Z_3$, since the splice deletes only copies of ports, which lie inside slabs. The pair $1,2$ uses old level $1$.
The pair $A+h_{\max}-2,A+h_{\max}-1$ uses old level $A-1$, and for $r=A+h_{\max}-3$ down to $r=3$ we let the pair
$r,r+1$ use an old level from (T2.2) different from the one used by the pair $r+1,r+2$. This is
possible because for $3\le r\le A+h_{\max}-3$ the interval (T2.2) contains
$\min(A-1,\,r,\,h_{\max},\,A+h_{\max}-1-r)\ge2$ levels.

In both cases the two ports of every $\hat Z_r$ are distinct: either they lie in different slabs,
or one of them lies inside a slab and the other does not. $\blacksquare$

**Proof of Theorem 1.1 by the tower.** Let $d\ge3$ and $s$ be proper. For three of the bins, Lemmas T1.1 and T1.2 give a cycle tower. Apply Lemma T2.3 once for each further bin. The
cycle at level $s$ is a Hamilton cycle of $\Gamma(a,s)$. $\blacksquare$

# Printed and formal statements for this note

Every step of this note has a formal counterpart in `lean/BrualdiLean/RealizationGraph/CycleTheorem/`
(and `theorem_1_1_tower` in `TraversalT2/ShortCycleTheorem.lean`), and each uses Lean's three
standard axioms only. The formal development numbers its own steps
differently: its "T1" is Lemma T1.1 and its "T2" is Lemma T1.2.

| result | printed | formal |
|---------------|------------------------|----------------------------------------|
| Lemma T1.1 | perimeter continuation | `perimeterEdge_continuation` (`T1.lean`), as printed |
| Lemma T1.2 | a Hamilton cycle through two prescribed perimeter edges | `t2Statement` (`T2Full.lean`), with the four block patterns of the table (`T2.lean`); the case of two edges at one gap is `T2SameGap.lean`, with the case $n=4$ in `FourRowBridge.lean`; the block of three puts its ears in its first or its last row as the text does |
| the three-bin tower | Lemmas T1.1 and T1.2; the end rungs of a gap give two perimeter edges on each level | `tripleTower` (`TripleTower.lean`), as printed: it takes the two end rungs of the first gap (`leftBoundaryEdge`, `rightBoundaryEdge`) as the two perimeter edges |
| Lemma T2.1 | the splice | `intervalSplice` (`IntervalSplice.lean`), as printed |
| Lemma T2.3 | uses only the spare edge of Lemma T2.2 | `bufferedLift` (`FirstLift.lean`), a stronger form: the new tower also carries, on each cycle, two further edges, distinct from each other and from the two ports |
| Theorem 1.1 | the tower of this note | `finalCycleTheorem` (`DimensionReduction.lean`); it is stated for capacity vectors, and `theorem_1_1_tower` carries it into the statement of the paper's `theorem_1_1`, with one further hypothesis, that the graph is not a path, which its proof does not use |
