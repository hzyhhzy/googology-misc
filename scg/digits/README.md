# Residues of SCG and SSCG · [中文版](README.zh-CN.md)

[SCG overview](../README.md) · [Calculator](digits.py) · [Finite checks](check.py)

**Paper proof, 26 December 2026.** The exchange arguments, optimality proofs and residue formulas here have not been formalized in Lean. The order type and growth bounds proved elsewhere in this repository do not imply these formulas.

## 1. Results and conventions

**Last 10 digits.** Counting the graph with no vertices, we obtain for every $n\ge3$

$$
 \mathrm{SCG}(n)\equiv\mathrm{SSCG}(n)\equiv1744155642-n\pmod{10^{10}}.
$$

| $n$ | SCG, last 10 digits | SSCG, last 10 digits |
|---:|---:|---:|
| 0 | `0000000006` | `0000000002` |
| 1 | `1744155641` | `0000000005` |
| 2 | `1744155640` | `9148290040` |
| 3 | **`1744155639`** | **`1744155639`** |
| 4 | `1744155638` | `1744155638` |

Run `python -B digits.py SSCG 3 -d 10` in this directory to reproduce the entry for SSCG(3). Sections 2–6 prove that an optimal sequence can finish with a particular class of path forests. Section 7 treats the exceptional inputs. Section 8 turns the final forest sequence into an exponential tower and gives an algorithm for general moduli.

**Last 100 digits.** Put $D=10^{100}$ and let

```text
C = 7410271554750056199499030243118119539938608272238391940057507016418226381247290314006550831744155642
```

Then

$$
\begin{aligned}
 \mathrm{SCG}(n)&\equiv C-n\pmod D &&(n\ge 1),\\
 \mathrm{SSCG}(n)&\equiv C-n\pmod D &&(n\ge 3).
\end{aligned}
$$

In particular, both $\mathrm{SSCG}(3)$ and $\mathrm{SCG}(3)$ end in

```text
7410271554750056199499030243118119539938608272238391940057507016418226381247290314006550831744155639
```

Section 8 also gives their exact tower form. Each height depends on a maximum length in a restricted graph game.

The remaining values are $\mathrm{SCG}(0)=6$, $\mathrm{SSCG}(0)=2$, $\mathrm{SSCG}(1)=5$ and

$$
 \mathrm{SSCG}(2)=3\cdot 2^{3\cdot2^{95}}-8.
$$

The last of these has residue modulo $D$

```text
4272412338825874218298301904880540927765175880854950608344695180506419208890529834057047399148290040
```

Graphs are finite, undirected and of maximum degree three. We allow isolated vertices, disconnected graphs and the empty graph. SCG admits parallel edges and loops, each loop contributing two to the degree. SSCG only admits simple graphs. Write $G\preceq H$ if a subdivision of $G$ is isomorphic to a subgraph of $H$. Edges may be deleted. We work up to isomorphism. A sequence is *bad* if $G_i\not\preceq G_j$ whenever $i<j$. The graph function is the maximum length of a bad sequence subject to $|V(G_i)|\le n+i$, starting at $i=1$.

Call the current vertex limit the *budget*. Each move increases it by one. For a graph class $X$, let $G_X(t)$ be the **next budget** after a longest bad sequence in $X$ starting at budget $t$. The graph function is thus $G_X(n+1)-n-1$. Finiteness of the unrestricted game's maximum ensures that the restricted games and continuations used below also have maxima. This is the only well-quasi-ordering result we need. In a class containing the empty graph, every longest play ends with it. Omitting it reduces each such maximum length by one.

Write $P_i$ for the path on $i$ vertices. Set $I=P_1$, $E=P_2$, $A=P_3$, and let $L$ be one vertex with one loop. Addition denotes disjoint union. For a finite set $R$ of connected types, let $[R]$ consist of graphs all of whose components belong to $R$, including the empty graph. Abbreviate $G_{[R]}$ to $G_R$. The main task is to show that both games, in the stated ranges, can finish with an unrestricted game on

$$
 S=\{I,E,A\}
$$

starting with a large enough budget. For comparison in the multigraph case we also solve the game on $T=\{I,E,L\}$.

## 2. Grouping moves with the same non-isolated part

Consider a class whose graphs can be written as $(p,v)$ with $p$ the graph after removing isolates and $v$ the total order. Assume all $v\ge c(p)=|V(p)|$ are permitted, and embedding is exactly the product order on $p$ and $v$. We use this rule only after verifying these assumptions.

In a longest play one cannot insert a strictly larger available graph just before the current graph if it fits the current budget. Indeed, such a graph cannot embed into any later graph by transitivity, and the insertion relaxes all later budgets.

Call an index $p$ fresh if no previous index is at most $p$. On its first use at budget $t$ a fresh index must have $v=t$, since otherwise we could insert a padded graph. For each move of index $q$, take the earliest index $p\le q$, allowing the move itself. This $p$ was fresh. If $q>p$, the later move has order less than the budget $t$ at which $p$ appeared. Then $(q,t)$ fits at that earlier time and is available by the choice of $p$. Inserting it just before $(p,t)$ gives a contradiction. Thus every index equals the earliest one below it, and the distinct indices in order of first appearance form a bad sequence.

The orders at index $p$ strictly decrease. If the first budget there is $t$, at most $t-c(p)+1$ moves use $p$. Process the distinct indices in their original order of first appearance, each time playing all orders from the current budget down to $c(p)$. Inductively the new budget at first use is at least the old one, and different indices allow no forward embeddings. The new play is at least as long. We may therefore use a single operation for each index, with budget update

$$
 t\longmapsto 2t-c(p)+1. \tag{1}
$$

An additional feasible index that can be inserted into this bad index sequence strictly improves the result by (1).

## 3. Exact play with three component types

Use $h=3$ for $S$ and $h=1$ for $T$. The index $(a,b)$ counts the copies of $A$ or $L$ and the copies of $E$, respectively. Its cost is $ha+2b$. The index order for $S$ is componentwise comparison of $(a,a+b)$, and for $T$ it is componentwise comparison of $(a,b)$. Together with total order these characterize embedding. Each target $P_3$ accommodates either a $P_3$ or one independent edge. We may use actual edges and assign unused vertices to isolates. In $T$ loops and edges need their own matching types. Section 2 applies.

**Proposition.** An optimal play takes rows $a$ from $\lfloor t/h\rfloor$ down to zero. In each row it starts with the largest affordable $b$ and counts down to zero. If the relative budget at the start of a row is $x=t-ha$, its final relative budget is

$$
 F(x)=(3+(x\bmod 2))\,2^{\lfloor x/2\rfloor+1}-5. \tag{2}
$$

Indeed, with $s=t-ha-2b$, performing (1) and decreasing $b$ by one replaces $s$ by $2s+3$. Initially $s=x\bmod 2$. Subtracting 2 at the virtual index $b=-1$ gives (2). This proves feasibility. For optimality we must allow arbitrary interleaving of rows.

### 3.1 A comparison that accounts for unused indices

Write $H_h(y)=F(y+h)$ for $y\ge-h$. This advances the relative budget by one row. The function $F$ is strictly increasing. Divide an optimal index play into segments. In $S$ start a new segment whenever $a$ sets a new minimum. In $T$ start one whenever **either coordinate** sets a new minimum. The first index always starts a segment.

At a segment end in $S$, let $i$ be the least $a$ so far. Set $c=3i$ and consider all indices with $a\ge i$. In $T$, let $i,j$ be the two minima, set $c=i+2j$, and consider $a\ge i,b\ge j$. Let $p$ count the indices in this region still unexcluded, ignoring affordability. It is finite. In $S$ the first index in row $i$ bounds the region that remains. In $T$ the two indices attaining the minima confine it to a finite rectangle. Initially use a virtual state $c=h(\lfloor t/h\rfloor+1),p=0$. At the end $c=p=0$ since the final graph is empty.

Let $y$ be the actual budget minus $c$. Compare with the greedy play just after completing row $c/h$, also relative to $c$, using the same virtual state initially. Our invariant says that this greedy relative budget is at least

$$
 w=y+\Delta(y,p),\qquad
 \Delta(y,0)=0,\quad \Delta(y,p)=y+2p-1\quad(p>0). \tag{3}
$$

We also maintain $y\ge3$ when $p>0$. Initially $-h\le y\le-1$. After any real segment $y\ge1$.

Suppose the next segment reduces $c$ to $c'=c-dh$, with $d\ge1$. Put $u=y+dh$. The first index costs $c'+e$ with $0\le e\le u$. Greedy play passes through $d$ rows and reaches at least $H_h^d(w)$, where superscripts on functions denote iteration.

Count the first operation in $M$ and use $M-1$ to bound the newly covered indices left unexcluded by it. At most $p$ old ones can remain.

* In $S$, for first index $(a,b)$ we have $e=2b$. Row $a+\ell$ retains at most $(b-\ell)_+$ indices. After the initial segment use $M=1+\sum_{0\le\ell<d}(b-\ell)_+$. For the **initial** segment use $M=1+b(b+1)/2$ to include all higher rows, even those initially unaffordable. Here $u\le3d-1$ implies $b+1\le2d$. In both cases $M-1\le du/2$.
* In $T$, if only the first coordinate falls, the index is $(i-d,j+b)$, with $e=2b$, $M=1+db$. If only the second falls, the index is $(i+k,j-d/2)$, with $d$ even, $e=k$, $M=1+dk/2$. These count the unexcluded cells in a horizontal or vertical strip. If both fall or this is the initial segment, $e=0$ and $M=1$. Again $M-1\le du/2$.

After the first operation the relative budget is $2u-e+1$. Each subsequent operation increases a relative budget $z$ to at most $2z+1$. If $p'$ indices remain, the number used plus $p'$ is at most $p+M$. For $z\ge0$,

$$
 z+\Delta(z,p')\le (z+1)2^{p'}-1.
$$

Thus a sufficient condition to preserve (3) is

$$
 (2u-e+2)2^{p+M-1}-1\le H_h^d(w), \tag{4}
$$

If $p'>0$, either $p>0$ or $M>1$. In the first case $y\ge3$. In the second, $u\ge2$ since a vertical strip in $T$ occurs after the initial segment and has $d\ge2$. The first operation therefore gives relative budget at least 3.

### 3.2 Dropping one row

Suppose $d=1,p=0$. Except for the initial segment of $T$, we must start with the largest affordable $b=\lfloor u/2\rfloor$, where in $T$ this counts the increment above the old minimum $j$. Any larger affordable choice could be inserted first because the new row is unrestricted. Within the segment only a decreasing run along that row is possible. A skipped intermediate value could also be inserted. In the initial segment of $S$ with $d=1$ we have $b\le1$, leaving no higher row. In the initial segment of $T$ with $d=1$ we have $u=0$ and just one operation.

If the row ends prematurely, the $p'>0$ unused indices correspond to $p'-1,\ldots,0$. Write $z$ for the actual relative budget at the segment end. Completing the row greedily adds at least $z+1$ from the final operation alone. Each of the preceding $p'-1$ operations adds at least one, doubled by that final operation. The resulting relative budget is at least $2z+2p'-1$, as required by (3). A complete row gives the comparison directly.

For $d=1,p>0$, we have $y\ge3$, $e=2b$, $M=1+b$. The left side of (4) increases with $b$. At $b=\lfloor u/2\rfloor$ that side plus one is

$$
 (u+2+(u\bmod 2))\,2^{p+\lfloor u/2\rfloor}.
$$

The right side plus five is $6\cdot2^{\lfloor y/2\rfloor}2^{p+\lfloor u/2\rfloor}$. Since $6\cdot2^{\lfloor y/2\rfloor}\ge y+7\ge u+4$ and the common factor is at least four, (4) follows.

### 3.3 Dropping at least two rows

Let $d\ge2$. A sufficient condition for (4) is

$$
 R_d=H_h^{d-1}(w)+h\ge (d+2)(w+dh)+2, \tag{5}
$$

Indeed $w\ge y+2p$ and $2u+2\le2^{u+1}$. The left side of (4) plus one is at most $2^{p+du/2+u+1}\le2^{R_d/2}\le F(R_d)$.

For $h=1,w\ge4$ or $h=3,w\ge3$, (5) holds already at $d=2$ by (2) and $F(x+1)-F(x)\ge4$ for $x\ge2$. Once true it persists, since $R_{d+1}=F(R_d)+h$, $F(R_d)\ge3R_d$ for $R_d\ge6$, and the right side of (5) grows by a factor of at most three. Substituting the remaining starting values into (5) leaves only $w=-h$ at $d=3$ and no cases at $d=4$. All exceptions have $p=0$.

The table gives bounds for the two sides of (4) in increasing order of $u$. Take $b=\lfloor u/2\rfloor$ and in $T$ also consider $k=u$ for a vertical strip when $d$ is even. These choices maximize the bounds because each unit increase in the exponent compensates for at most a halving of the prefactor. For $T$ with $d=2,u=1,2$ the table even allows a fictitious vertical strip.

| $h$ | $d$ | $u$ | Left side at most | Right side |
|---|---|---|---|---|
| 1 | 2 | 1,2,3,4,5 | 5,15,39,95,223 | 7,19,91,379,6139 |
| 1 | 3 | 2 | 31 | 91 |
| 3 | 2 | 3,4,5,6,7,8 | 11,47,63,255,319,1279 | 19,43,187,763,12283,196603 |
| 3 | 3 | 6 | 511 | 12283 |

The only troublesome entry has $h=3,d=2,u=4,b=2$. After the first operation the relative budget is 5 and at most three indices remain, of additional costs 0, 2 and 3. Ending the segment immediately requires at most $2\cdot5+2\cdot3-1=15$ in (3). Taking cost 0 next clears the region and leaves 11. Taking cost at least 2 next leaves at most 9, so including unused indices the bound is $(9+1)2^2-1=39$. All are at most 43. This proves (3) throughout and hence the proposition.

### 3.4 One more unit of initial budget

For $Q=S,T$ and $t\ge2^{128}$,

$$
 G_Q(t+1)\ge G_Q(t)^8. \tag{6}
$$

Align the two greedy plays at their highest common row. After it, the smaller relative budget is $F(t\bmod h)\ge1$ and the larger is strictly greater, including at a row boundary since $F(0)+h>h-1$. Apply $H_h$ to both. After one more row the smaller value is at least 7 and the gap at least 4. After another the smaller is at least 91 and the gap at least 32. One further row gives a ratio of at least $2^{16}$ by $F(x+2)+5=2(F(x)+5)$. At every subsequent row the larger result is at least the eighth power of the smaller, using $2^{x/2}\le F(x)\le2^{x/2+3}$. There are more than enough rows.

## 4. Bounds for finitely many component types

A *downset* of connected types contains every nonempty connected graph embedding into any of its members, within the relevant game's universe. If $R$ is such a downset, then $[R]$ is downward closed since a connected graph embeds into a single component. If $|R|=d$, every type in it has at most $d$ vertices. Indeed a connected graph of order $s$ has connected subgraphs of every order from 1 to $s$. There are finitely many downsets of a given size. Any larger finite downset contains one of size $d$ by successively removing maximal elements.

For $x\ge2$ put

$$
 B_2(x)=2^x,\qquad B_{r+1}(x)=B_r^{\,x}(x).
$$

Superscripts here denote iteration. Each $B_r$ is strictly increasing, is at least $2^x$ and satisfies $B_r(2x)\ge B_r(x)^2$. The last assertion is immediate at rank two. At higher ranks one extra iteration suffices to square an output of at least four.

### 4.1 Upper bounds allowing arbitrary interleaving

To encode terms in one copy of $\mathbb N^r$, assign each a vector with coordinates at most its current budget. Within that copy, a coordinatewise increase in the weak sense from an earlier term to a later one must imply a forward embedding. We require no relation between copies. Pad lower dimensions with zeros. Each copy gives a bad subsequence, but the budget may grow through uses of other copies between visits.

**Coarse bound.** For $1\le r\le8$ and $t\ge128$, a bad sequence starting at budget at most $t$ and encoded in at most $t^4$ copies of $\mathbb N^r$ ends with next budget at most

$$
 B_{r+1}(t^6). \tag{7}
$$

For $r=1$, a copy first visited at budget $v$ contributes at most $v+1$ terms. Order the copies by first use. If the preceding copies contribute $a$ terms in total, the next copy first appears by budget $t+a$. Thus the final budget is at most $(t+1)2^{t^4}-1$.

For $r\ge2$, after the first vector $x$ in a copy, every later vector there falls short of $x$ in some coordinate. Record the first such coordinate and its value, then remove it. This gives at most $r\max_i x_i$ copies of $\mathbb N^{r-1}$. End a segment at each first visit to an original copy, allowing a final segment afterwards. There are at most $t^4+1$ segments. Starting with $v=t$, use $v$ to bound the budget at the start of a segment. Prior to the next first visit there are at most $rt^4v\le(v^2)^4$ available lower-dimensional copies. Induction at $v^2$ bounds the next budget including the first visit by $B_r(v^{12})+1$. Use this as the next $v$. Since $v^{12}\le2^v$ for $v\ge128$, three iterations of $B_r$ suffice per segment. Now $3(t^4+1)\le t^6$ proves (7).

**Sharper bound.** Put $M_0=2^{128}$, $m\ge M_0$, $b=2^{m^4}$. From an initial budget at most $m+1$, with $K\le m$ copies of $\mathbb N^r$ and at most $b$ copies of $\mathbb N^{r-1}$ for $2\le r\le7$, the next budget is at most

$$
 B_r^{\,K+1}(b^7). \tag{8}
$$

Split at first visits to the higher-dimensional copies. Start with $v=b$. Each segment has at most $b+rKv\le v^4$ available lower-dimensional copies, so use $v'=B_r(v^6)+1$ by (7). Since $v^7\ge16v^6$, repeated doubling of the argument gives $(v')^7\le B_r(v^7)$. There are at most $K+1$ segments, proving (8). The coefficient one on $K$ matters here.

### 4.2 Lower bounds for downsets

Let $H$ be maximal in $R$ and have order $c$. Play a layer with a fixed number $q$ of copies of $H$ and otherwise arbitrary components in $R\setminus\{H\}$. Decrease $q$ one at a time to zero. A source $H$ must occupy an entire target $H$. Hence no forward embedding goes from a higher layer to a lower one, and copies of $H$ cancel within each layer. We can play the full remaining game at relative budget obtained by subtracting $cq$, gaining $c$ in relative budget at each layer change.

For $2\le r=|R|\le9$ and $t\ge2^{r+10}$,

$$
 G_R(t)\ge B_r(\lfloor t/64\rfloor). \tag{9}
$$

For $r=2$ the sole type other than an isolate has cost one or two. Counting down its multiplicity and padding with isolates achieves at least (2). For $r\ge3$, choose any maximal type and start at $q=\lfloor t/(2c)\rfloor$. Every layer starts with relative budget $z\ge t/2$, so induction applies. One layer yields at least $B_{r-1}(\lfloor z/64\rfloor)\ge64(z+1)$ because $z\ge2^{r+9}\ge4096$. Two layers therefore yield at least $B_{r-1}(z)$. Since $c\le9$, there are at least $\lfloor t/64\rfloor$ pairs of layers. This proves (9).

We also need a bound strictly exceeding (8). Suppose $d=r+1\in[3,8]$, $|R|=d$, and $c$ is the least order among maximal types in $R$. For $m\ge M_0$, put $K=\lfloor m/c\rfloor$, $b=2^{m^4}$. Then

$$
 G_R(2m-8)> B_r^{\,K+1}(b^7). \tag{10}
$$

Use a maximal type of order $c$ and start at $q=K+4$. The first relative budget is at least $m-40\ge m/2$. By (9), after two layers it is at least

$$
 2^{\lfloor 2^{\lfloor m/128\rfloor}/64\rfloor}>128 b^7 .
$$

If a layer starts with $z\ge128v$ and $v\ge b^7$, it yields at least $B_r(2v)\ge B_r(v)^2>128B_r(v)$. There are $K+3$ layers left, more than enough.

## 5. Reserving the downset entered last

Let $X$ be the full graph class with $d=8$, or let $X=[P]$ for a downset $P$ of $d+1$ connected types, $3\le d\le7$. In a longest play in $X$, record for each allowed $d$-element downset $R$ the budget at first entry into $[R]$. In the second case require $R\subset P$. All entries exist since play ends with the empty graph. Let $m$ be the latest of these budgets and fix any $R$ attaining it. Call that move the cut.

**Separation lemma.** If $m\ge M_0$, there is a longest play consisting of a prefix entirely outside $[R]$, then a full game on $[R]$ starting at some budget $v\ge m$. More precisely, with initial budget $t$,

$$
 G_X(t)=G_R\big(G_{X\setminus[R]}(t)\big). \tag{11}
$$

Write $W$ for the fixed prefix before the cut. The suffix below starts strictly after the cut. No member of $W$ embeds into any graph in $[R]$.

### 5.1 At most $d-1$ component types of high multiplicity

For a suffix graph let $J$ consist of its types with at least $m$ occurrences. If the downward closure of $J$ among connected types had size at least $d$, it would contain a $d$-element downset $U$. By the cut a graph in $[U]$ of order at most $m$ has already appeared. Map its components into distinct target components of suitable types in $J$. This gives a forbidden embedding. Thus $|J|\le r=d-1$, and equality implies that $J$ is itself a downset.

Let $D_0$ be the union of the remaining components. For each fixed pair $(J,D_0)$ use the multiplicities of types in $J$ as coordinates. Componentwise comparison suffices for embedding. In the finite case there are at most $2^8m^8\le m^9$ pairs.

For the full graph class we also have a uniform bound. Any connected component of order at least eight contains a connected subgraph of order eight. Take a maximal family of vertex-disjoint connected eight-vertex subgraphs. No type occurs $m$ times in the family, since its connected downset has at least eight members and the preceding embedding argument would apply. There are at most $4^{36}=2^{72}$ types on eight vertices by recording edge multiplicities, including loops. Hence at most $8m\cdot2^{72}$ vertices are selected. Upon deleting them every remaining component has order at most seven. In each original component of order at least eight every surviving piece touches the deleted set by an edge. The combined original order of these components is at most $1+3\cdot7=22$ times the selected vertex count.

Types in $J$ have at most seven vertices, and there are fewer than $2^{60}$ types of these orders in all. Counting the small types of multiplicity less than $m$ as well gives $|V(D_0)|\le2^{90}m$. The same multiplicity encoding bounds the number of pairs $(J,D_0)$ by

$$
 2^{2^{60}}(2^{90}m+1)\,4^{(2^{90}m)(2^{90}m+1)/2}
 \le b=2^{m^4}.
$$

The counting argument also works if we raise the multiplicity threshold and its corresponding bounds to any $M\ge\max(m,M_0)$, since all the required downsets have still been visited by the cut.

### 5.2 An outside graph with $r$ types of high multiplicity

Suppose a suffix graph outside $[R]$ has $|J|=r$. After $W$ we can then play a full game on $[J]$ with a fixed outside component $H$ of order at most nine added to each move.

If $J\not\subset R$, choose $H$ maximal in $J\setminus R$. Downward closure of $R$ makes it maximal in $J$ too. If $J\subset R$, take a connected subgraph $H\notin R$ of a component of $D_0$ outside $R$. Order at most $d+1$ suffices since members of $R$ have order at most $d$. In this case $H$ cannot embed into a $J$-component. Both choices allow cancellation of the added $H$, preserving badness.

We must check that $W$ allows the new play with unbounded multiplicities. If a member of $W$ embedded into $H+Z$ for $Z\in[J]$, the embedding would use at most $m-1$ components of $Z$. These and the fixed $H$ can be accommodated in the witness suffix graph. Even if $H\in J$, at most $m$ copies of its type are needed. This would embed a prefix term into the witness, a contradiction.

The new outside play reaches a budget of at least $G_J(m-|V(H)|)+|V(H)|$. Put $z=m^9$ in the finite case and $z=b$ in the full case. By (7) the original suffix reaches at most $B_{r+1}(z^6)$. By (9) the new budget exceeds $64(z^6+1)$. In the finite case use $2^{\lfloor(m-9)/64\rfloor}>64(m^{54}+1)$. In the full case $r=7$ and $B_7(x)\ge2^{2^x}$. Following the new prefix with a full $[R]$ game now beats the old maximum by (9). This contradiction rules out such an outside graph.

### 5.3 Counting the remaining copies of dimension $r$

Any remaining suffix term with $|J|=r$ lies in $[R]$. Then $J=R\setminus\{H\}$ with $H$ maximal in $R$. Let $k_H$ be the number of copies of $H$ in the cut graph. The suffix term must contain fewer than $k_H$ copies. Otherwise, with at least $m$ copies of every other type, it would contain the cut graph. For each fixed $H$ and its multiplicity one copy of $\mathbb N^r$ suffices. The total number of such copies is at most

$$
 \sum_{H\text{ maximal in }R} k_H\le\lfloor m/c\rfloor=K ,
$$

where $c$ is as in (10). The other terms need at most $b$ copies of $\mathbb N^{r-1}$ by Section 5.1. Hence (8) applies.

Suppose some suffix graph outside $[R]$ has more than $m$ vertices. Keep a connected outside subgraph of order at most nine and pad it with isolates. Counting down from order $m$ to its own order gives at least $m-8$ moves. They are all subgraphs of the witness, so can follow $W$, and they all lie outside $[R]$. Playing $[R]$ from a budget of at least $2m-8$ then beats (8) by (10), a contradiction.

### 5.4 The exchange

Every outside graph in the suffix now fits at budget $m$. Move all of them just before the cut in their original order. Outside graphs cannot embed into inside graphs, and inside graphs get at least as much budget as before. This gives a longest play in two parts. We may replace the first part by a longest outside game, then play a longest inside game from the resulting budget. This proves (11) without assuming that every prefix admits a globally optimal continuation.

## 6. Why both games can finish with $S$

### 6.1 The full game's cut occurs late enough

It suffices to construct large lower bounds for $\mathrm{SSCG}(3)$ and $\mathrm{SCG}(1)$. The same sequences are legal at larger inputs.

* For simple graphs start at budget 4 with $K_4$ and then $K_4$ minus one edge. At budget 6 start a game with a fixed triangle added to each $[S]$ move. Neither earlier graph embeds into these disjoint unions, and the triangle cancels within this segment. Since $G_S(3)=19$, the next budget is 22. Now add a fixed claw $K_{1,3}$ to each move of a new $[S]$ game. All earlier graphs have cycles. The claw also cancels.
* For multigraphs start at budget 2 with three parallel edges on two vertices. Play $3L$, then $2L+2I,2L+I,2L$, then $L+6I,\ldots,L$. The next budget is 14. Play a fixed claw plus an $[S]$ game.

In both cases the budget now reaches at least $4+G_S(10)>2^{19}$ by (2). Every earlier graph contains a cycle or a vertex of degree three. Thus we can play all linear forests with components among $P_1,\ldots,P_9$. By (9) we reach at least $B_9(8192)$. If the full game's cut for $d=8$ had $m<2M_0$, using $2M_0$ as threshold in Section 5.1 and then (7) would give at most $B_8((2^{(2M_0)^4})^6)$. This is smaller because $B_8(8192)\ge B_3(8192)>2^{6(2M_0)^4}$ and one more iteration of $B_8$ suffices. Hence $m\ge2M_0$.

By (11) we may finish with a full game on an eight-element downset. Every connected graph of order at least three contains $A$, for both simple graphs and multigraphs. There are only seven connected multigraph types of order one or two. On one vertex they are $I,L$. On two vertices a single connecting edge permits loops at zero, one or both ends. Two or three connecting edges permit none. The eight-element downset therefore contains $S$.

### 6.2 Repeated separation in finite downsets

Let $P$ be a downset of connected types with $3\le |P|\le8$. At size three we have only $S$ or $T$. Any type of order at least three forces all of $S$. Among connected types of order at most two, any type other than $I,E,L$ contains an edge and a cycle, so its downset has at least four members. In particular, a double edge is a subdivision of a loop.

At larger sizes set $d=|P|-1$ and apply (11) in $[P]$ for any $t\ge M_0$. Each $d$-element downset removes one maximal type. If the last entered is $R=P\setminus\{H\}$, every outside term contains a copy of $H$. Removing one copy identifies outside plays with arbitrary $[P]$ plays starting at budget $t-c$, where $c=|V(H)|$. The maximal component cancels in an embedding, and adding it back preserves embedding. Hence

$$
 G_P(t)=G_{P\setminus\{H\}}\big(G_P(t-c)+c\big). \tag{12}
$$

For other maximal types the right side is still an achievable lower bound. The choice of $H$ may depend on $t$.

By (6) and induction on $|P|$, for $t\ge M_0$ we have

$$
 G_P(t+1)\ge G_P(t)^8. \tag{13}
$$

Indeed, replay the same outside prefix from (11) with the extra unit of budget and apply the induction hypothesis to the inside game starting at least one unit higher.

Suppose $S\subseteq P$ and $|P|\ge4$. The only way (12) can lose a member of $S$ is $H=A$. If $A$ is maximal, every other member has at most two vertices. Some other maximal type $B$ of order $e\le2$ exists, since the connected downset of $A$ is just $S$. For $t\ge M_0+3$ put

$$
 v=G_P(t-3)+3,\qquad v'=G_P(t-e)+e.
$$

By (13), $v'\ge(v-3)^8>64((v+1)^6+1)$. After removing $A$, one copy of $\mathbb N^d$ encodes component multiplicities. After its first term we have at most $dv$ copies of $\mathbb N^{d-1}$. Applying (7) at $v+1$, then (9), gives

$$
 G_{P\setminus\{A\}}(v)\le B_d((v+1)^6)
 < B_d(\lfloor v'/64\rfloor)\le G_{P\setminus\{B\}}(v').
$$

Thus a maximizing choice in (12) cannot discard $A$.

By Section 6.1 the first cut has $m\ge2M_0$, and all subsequent starting budgets are at least as large. Each separation from eight types down to three retains $S$, leaving exactly $S$.

In summary, for $\mathrm{SSCG}(n)$ with $n\ge3$ and $\mathrm{SCG}(n)$ with $n\ge1$, some $t\ge2M_0$ gives the exact length

$$
 G_S(t)-n-1. \tag{14}
$$

More precisely, take $t=G_{X\setminus[S]}(n+1)$ for the relevant full class $X$. The separated prefixes all lie outside $[S]$, and any such outside play can be followed by a full $[S]$ game. A longest outside play therefore realizes (14). The two games need not give the same $t$.

## 7. Small inputs, especially SSCG(2)

In the simple game with one vertex allowed initially, only the empty graph can follow a one-vertex move. With two vertices allowed, take an edge followed by $3I,2I,I,0$ for length five. In the multigraph game with one vertex allowed, take $L$ first. This rules out all cycles, parallel edges and loops. At most one edge can be played on the next turn, giving maximum length six. The insertion argument of Section 2 proves optimality in each case.

For $\mathrm{SSCG}(2)$ the initial budget is three. The first graph must be a triangle, leaving only forests. Let $Y=K_{1,3}$. For moves two to four, the impossibility of inserting a strictly larger available graph gives the following branches. The prefix graphs at these cuts have no isolates, so smaller forests can be padded to the budget. Maximality for ordinary subgraph inclusion already gives a necessary condition.

| Prefix | Budget | Candidates |
|---|---:|---|
| Triangle | 4 | $P_4$ or $Y$ |
| Triangle, $P_4$ | 5 | $Y+I$ or $A+E$ |
| Triangle, $Y$ | 5 | $P_5$ |
| Triangle, $Y,P_5$ | 6 | $P_4+E$ or $2A$ |

The first row needs only the four-vertex trees. Excluding $P_4$ leaves star components, and excluding $Y$ leaves paths. For the last row partition six into paths of order at most four. The accompanying script also enumerates these forests.

**Main branch.** Play the triangle, $Y,P_5,P_4+E$. Starting at budget seven the remaining class consists exactly of $[S]$ and $P_4$ plus isolates. Section 2 still applies. The pure $S$ indices that fit in the extra index $P_4$ are the empty index, $E,2E,A$. Each uses actual edges. A $P_4$ cannot embed into a graph of $[S]$.

It pays to move the $P_4$ index to the front. If absent, prepend it. If present, all preceding pure indices cost at least five because every pure index of cost at most four embeds into $P_4$. By (1), doing cost four before cost $c\ge5$ gives $c-4$ more budget than the reverse order. Each swap is legal. Thus we play $P_4+3I,\ldots,P_4$ first, then pure $S$ from budget 11. The four rows in (2) give the relative budget changes

$$
 2\longmapsto7,\qquad
 10\longmapsto187,\qquad
 190\longmapsto3\cdot2^{96}-5,\qquad
 3\cdot2^{96}-2\longmapsto3\cdot2^{3\cdot2^{95}}-5.
$$

Subtracting the initial budget of three gives the claimed length.

**Other branches.** After the triangle, $P_4,Y+I$, the only possibility outside $[S]$ is a single $Y$, which can be moved to the front. Hence the next budget is at most $G_S(7)$.

After the triangle, $P_4,A+E$, only matchings plus isolates or one $A$ or $Y$ with isolates remain. After the triangle, $Y,P_5,2A$, a matching and isolates can be accompanied by at most one $A$ or $P_4$. Relax each case to a three-row game starting at budget seven. Rows 0, 1 and 2 correspond to no extra component, one $A$, and one $Y$ or $P_4$ as appropriate to the branch. At fixed row and fixed number $b$ of extra independent edges, orders strictly decrease. Weak increase in all three of row, edge count and total order implies embedding, since the extra four-vertex component contains $A$ as an ordinary subgraph.

Before entering row 0 or 1, only row 2 is used. If this part is nonempty, its first term has at most one extra edge. A later term there with more edges must have smaller order than that first term, so could not have two extra edges. Two one-dimensional copies suffice, giving a budget at most $8\cdot2^2-1=31$. If row 1 comes next, until row 0 is reached the edge count in either row 1 or 2 is at most 14. The first row 1 graph has order at most 31 including its three-vertex extra component, so any later such graph with $b\ge15$ contains it. Using $2\cdot15$ one-dimensional copies gives budget below $32\cdot2^{30}=2^{35}$. Direct entry into row 0 satisfies the same bound. Once row 0 occurs, all rows must have $b\le2^{35}$. The next budget at the end is thus at most

$$
 (2^{35}+1)\,2^{3(2^{35}+1)}<2^{2^{38}}.
$$

This is strictly below the main branch and exhausts all cases.

## 8. The tower and its stable residues

For $S$, each row ends with an odd relative budget $F(x)$. Add three before the next row, so from the second row onwards the relative starting budget $x$ is even. Set $z=(x+2)/2$. The transition between rows, including a virtual transition after the last row, becomes

$$
 z\longmapsto f(z)=3\cdot2^{z-1}.
$$

Write $t=3q+r$ with $0\le r<3$. After the first row we start with $z=(F(r)+5)/2$, giving seeds $s_0=3,s_1=4,s_2=6$. There are $q$ rows left, so $z_*=f^q(s_r)$ after the final operation. Since $G_S(t)=2z_*-5$, (14) gives the exact length

$$
 2 f^q(s_r)-6-n=3\cdot2^{f^{q-1}(s_r)}-6-n. \tag{15}
$$

At $n=3$ both graph functions take the form $3\cdot2^{f^{q-1}(s_r)}-9$. In particular both are divisible by three. Their outside games determine $q,r$ separately. The numerical heights have not been computed.

### 8.1 General moduli

**Stabilization theorem.** For $m\ge1$, $s\ge2$ and $2^q\ge m$,

$$
 f^q(s)\equiv Z_m\pmod m. \tag{16}
$$

Here $Z_m$ depends only on $m$. Both seed and height may vary. Extra iterations at the beginning simply produce a new seed of at least two.

Induct on $m$, writing $m=2^a b$ with $b$ odd. Prove the slightly stronger bound $q\ge\lfloor\log_2 m\rfloor$ for even $m$ and use $q\ge\lceil\log_2 m\rceil$ for odd $m$. The case $m=1$ is immediate. If $a\ge1$, then $q\ge a$. Since $f(x)\ge x+1$, we get $f^{q-1}(s)-1\ge q$, giving zero modulo $2^a$. If $b>1$, then $\varphi(b)<b$ is even. Both height bounds imply

$$
 q-1\ge\lfloor\log_2\varphi(b)\rfloor.
$$

Induction fixes the previous iterate modulo $\varphi(b)$. Since 2 is coprime to $b$, Euler's theorem fixes the final iterate modulo $b$. Combining the two parts by the Chinese remainder theorem proves (16) and gives an algorithm independent of $q$.

$$
 Z_m\equiv0\pmod{2^a},\qquad
 Z_m\equiv 3\cdot 2^{(Z_{\varphi(b)}-1)\bmod\varphi(b)}\pmod b\quad(b>1).
$$

Here $t\ge\max(2^{129},n+1)$, so $q\ge\lfloor\max(2^{129},n+1)/3\rfloor$. In particular, for every $1\le m\le2^{\lfloor 2^{129}/3\rfloor}$ each graph function $N$ in its stated range satisfies

$$
 N(n)\equiv 2Z_m-6-n\pmod m. \tag{17}
$$

At fixed modulus it is $N(n)+n$ that stabilizes. Increasing $n$ by one decreases the residue of $N(n)$ by one modulo $m$. For any larger fixed modulus, (17) also holds for all sufficiently large $n$.

### 8.2 Sharp uniform height for the last $k$ digits

For the three seeds, $q=k+1$ iterations suffice for the last $k$ digits, $k\ge1$. The power of two is already handled above. All three seeds give multiples of four after one iteration and at every later stage. If two such values agree modulo $5^j$, their difference is a multiple of $4\cdot5^j$. Since $\varphi(5^{j+1})=4\cdot5^j$, the next values agree modulo $5^{j+1}$. Starting at $j=0$, take $k$ more steps. This works for all $s\ge3$, so extra height makes no difference.

This is the least uniform height when any of the three seeds may be chosen. Write $\nu_5$ for the exponent of five. For distinct positive multiples of four $x,y$,

$$
 \nu_5(f(x)-f(y))=\nu_5(2^{|x-y|}-1)=1+\nu_5(x-y).
$$

Indeed, write $|x-y|=4\cdot5^ju$ with $5\nmid u$. Since $2^4=1+15$, raising it to the power $u$ and subtracting one leaves exactly one factor of five. Each further fifth power adds exactly one to the valuation of the difference from one by the binomial expansion. The difference of $f(3)=12$ and $f(4)=24$ is prime to five, so $f^k(3)-f^k(4)$ has exactly $k-1$ factors of five. Multiplication by two and subtraction of the same constant still leave distinct residues modulo $5^k$. This sharpness assertion concerns the recurrence and does not require all seeds to occur in optimal graph games.

Thus 11 iterations suffice modulo $10^{10}$ and 101 suffice modulo $10^{100}$. Both are far below the height in (15).

### 8.3 Reproducing the computation

For 100 digits start at $6144=f^2(3)$ and use modular powers. The first exponent exceeds 100. All subsequent least nonnegative residues are nonzero multiples of $2^{100}$, so subtracting one still gives a sufficiently large exponent for the power of two. Since $4\cdot5^{99}\mid D$, the reduced exponent also works for the odd part.

```python
D = 10**100
z = 6144
for _ in range(101):
    z = 3 * pow(2, z - 1, D) % D
C = (2*z - 6) % D
print(f"{C:0100d}")
print(f"{(C-3) % 10**10:010d}")
```

An independent algorithm lifts the fixed point one base-five digit at a time, choosing a representative divisible by four and finally combining it with $z\equiv0\pmod{2^k}$. For precisions 1 through 100, [check.py](check.py) compares decimal iteration, lifting and the algorithm of (16). It also checks examples for every $1\le m\le1024$ using a common multiple of the periods. Run in this directory with Python 3.9 or later.

```sh
python -B digits.py SSCG 3 -d 10
python -B digits.py SCG 3
python -B digits.py SCG 3 -m 7
python -B check.py
```

The default is 100 digits. Option `-m` uses trial division to compute the totient of each odd part, so it works best for small moduli or those with small prime factors. Option `-d` requires no factorization.

## 9. Background and verification scope

* [MathWorld, Subcubic Graph Number](https://mathworld.wolfram.com/SubcubicGraphNumber.html) gives definitions, finiteness and three small values. We follow the counting convention used in this repository.
* [Adam P. Goucher, Graph minors](https://cp4space.hatsya.com/2013/01/13/graph-minors/) discusses the path-forest construction and the optimality conjecture for SSCG(2). Section 7 gives a separate argument counting the empty graph. The same expression with a final subtraction of eight appears in [OEIS A300403](https://oeis.org/A300403).
* [Geir Barstein, The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/pdf/2612.03285v1) inspired the use of reserved downsets, exchanges and counts by dimension. We do not invoke a result about TREE. The arguments here concern graph embedding and components of different costs.
* [The Lean theorems in this repository](../lean/SCGResults.lean) address order type and growth. The finite numerical checks accompanying this proof do not formalize the general arguments of Sections 2–7.
