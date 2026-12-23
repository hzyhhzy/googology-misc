# 末高列的闭包值

沿用[有限扫描](tower-scan.zh-CN.md)和[序数运算](tower-order.zh-CN.md)的记号。本篇只研究在一个固定前缀后追加普通低指令和一个末高列时的有限计算。把实际复制得到的前缀与这些低指令联系起来还需要复制引理。

## 1. 低指令的参数函数

固定一趟 $R$ 和一个旧前缀 $B$。在它之后试加 $L_p^y$，其中 $y>0$。这里“普通”意味着这是一个外给权的低指令，不因这个指令本身而写入额外标记。设新基数为 $\kappa=\Omega_k$。先让 $y<\kappa$，在已打开一个新地址的趟中还允许 $y=\kappa$。所用的 $y$ 均是合法有限记号。

所有触发路径和是否收到高控制均与 $y$ 无关。以前缀的量为常数，实际控制量与指数增量的计算只用三种函数
$$
 y,\qquad \omega^{c+f(y)},\qquad F_l(x,A(y),r(y)).
 \tag{1}
$$
最后一种的 $r$ 是实际控制量，$A$ 是更深一趟的指数增量。后两者都是由更短的计算得到的函数。在使用 $F_l$ 时 $A$ 取第 $l$ 层主项，并满足[参数上界](tower-scan.zh-CN.md#6-跨趟比较)
$$
             e(K_{\Omega_l}(A(y)))\le\max(e(x),e(r(y))).
             \tag{2}
$$
这个估计也适用于外给权的末低指令。打开过的旧前缀可以含有此前的标记，它们只是常数的一部分。

**严格递增性。** (1) 中各函数均严格递增，且函数值不小于 $y$。这里只比较定义域中的两个有限记号。

只有 $F$ 需要证明。写 $b(y)=\max(e(x),e(r(y)))$。沿任意递增的参数，起点原子和它的层号不降。若换到更高层，输出就严格增大。若输出的层不变，把各 $A(y)$ 换到该输出层的上一层，得严格递增的主项 $D(y)$。若后一个输出按 $P_b+D$ 给出，则严格递增性由主项严格增长及起点下标不降得到。若后一个输出恰好是 $b$，则此前的 $x,r$ 都严格小于 $b$，用区间性质得到以前的输出严格较小。

## 2. 到达带小参数的任意下界

本节对在 $y=\kappa$ 仍有定义的函数 $f$ 进行讨论，因而其中的 $F_l$ 都有 $l>k$。对**每个** $0<y<\kappa$ 有
$$
       Q<f(\kappa),\qquad K_\kappa(Q)<y
       \quad\Longrightarrow\quad Q<f(y).
       \tag{3}
$$
这里 $Q$ 是任意合法有限记号，不限于主项。$Q<\kappa$ 时约定 $K_\kappa(Q)=Q$。

按 (1) 的有限计算归纳。若 $f(\kappa)=\kappa$，直接用 $f(y)\ge y$。对 $\omega^{c+g(y)}$，当 $Q>0$ 时，取首项指数 $q<c+g(\kappa)$。若 $q<c$ 已足够，否则解 $c+u=q$。$u$ 是 $q$ 的康托尔尾段，参数界不增，因而对 $g$ 用归纳假设即可。首项正好是 $\varepsilon$ 数时，它的指数就是该数本身。

考虑
$$
              f(y)=F_l(x,A(y),r(y)),\qquad f(\kappa)>\kappa.
$$
若 $f(\kappa)=r(\kappa)$，用 $f(y)\ge r(y)$ 及归纳假设。否则，记
$$
 b=\max(e(x),e(r(\kappa))),\quad j=\ell(b),\quad
 D=S_{l,j+1}(A(\kappa)),\quad P_{f(\kappa)}=P_b+D.
$$
必有 $j\ge k$。在指定的 $y$ 处，输出也在第 $j$ 层且严格大于 $\Omega_j$。若 $x\ge\Omega_j$ 就已成立。其余情形 $r(\kappa)\ge\Omega_j$，等号时 $P_{\Omega_j}=0$ 且 $x<\Omega_j$，应当恰停，与所考虑的情形冲突。所以这里只剩 $r(\kappa)>\Omega_j$，对 $r$ 在下界 $\Omega_j$ 处用归纳假设即可，因为 $K_\kappa(\Omega_j)=0<y$。

若 $Q<\Omega_j$ 至此完成。否则 $d=e(Q)$ 在第 $j$ 层，$K_\kappa(P_d)\le K_\kappa(Q)<y$。只需证 $f(y)>d$，因为 $f(y)$ 自己就是 $\varepsilon$ 数。若 $d<b$，用 $x\ge b$ 或对 $r$ 在下界 $d$ 处应用归纳假设。以下设 $d\ge b$。把 $P_b$ 中严格小于 $D$ 的尾部去掉，余下 $P^-$，于是
$$
      P_b=P^-+B',\qquad P_d=P^-+T,\qquad B'\le T<D.
$$
$P^-$ 和 $T$ 的低参数均小于 $y$。把 $T$ 换回第 $l$ 层，不改变这个参数界。对 $A$ 在同一个 $y$ 处使用归纳假设得
$$
                       D(y)=S_{l,j+1}(A(y))>T.
                       \tag{4}
$$

再证 $P_{b(y)}\ge P^-$，且恰停在起点原子时严格大于它。若 $x\ge b$，则 $b(y)=b$，不发生恰停。若 $P^-=P_b$ 且 $x<b$，则 $K_\kappa(b)<y$，并且 $r(\kappa)>b$。若 $r(\kappa)=b$，因 $P^-=P_b$，原应停在 $b$，矛盾。故此时用归纳假设使 $r(y)>b$。

若 $0<P^-<P_b$，由[前缀性质](tower-order.zh-CN.md#2-有限的合法性条件)可直接取 $a=E_j(P^-)<b$。有 $K_\kappa(a)=K_\kappa(P^-)<y$，故用归纳假设使 $r(y)>a$。若 $b(y)=a$ 则不能恰停，若恰停则 $P_{b(y)}>P^-$。$P^-=0$ 时已经证明 $f(y)>\Omega_j$，故恰停时也有 $P_{b(y)}>0$。

因此，无论是一般情形还是恰停，都有
$$
            P_{f(y)}\ \ge\ P^-+D(y)\ >\ P^-+T=P_d.
$$
最后一个严格不等式用了 (4)。这就证明了 (3)。这条逐点估计还可用于[真实展开所需的有限指标](tower-response.zh-CN.md)。

## 3. 末高列的值

现在固定 $H_{p,s}$，先不把它放入。取 $x=X_s(B)$。对普通试算 $B L_p^y$，记指数增量为 $m_v(y)$，上层实际控制量为 $\tau_v(y)$。记在 $R,v$ 趟对同一普通低指令得到的边界增量为 $D_v(y)$。在从 $p$ 到 $s$ 的触发路径上，令 $I$ 是收到高控制的地址集，包括可能的 $s$。

未收到高控制的 $s$ 满足 $D_s(y)=m_s(y)$（$y<\kappa$），因为触发路径没有读到任何原有的 $H_s$。因而 $D_s(\kappa)=\kappa$。确实它至少为 $\kappa$，若严格较大，对 $Q=\kappa,\ y=1$ 用 (3) 得 $D_s(1)>\kappa$，与 $m_s(1)<\kappa$ 矛盾。路径上收到高控制的 $v$ 满足 $D_v(y)\ge\kappa$，由严格递增性有 $D_v(\kappa)>\kappa$。故[有限扫描第 3 节](tower-scan.zh-CN.md#3-打开的高叶)的 (3) 恰好是
$$
                     A=\max\bigl(\{\kappa\}\cup\{D_v(\kappa):v\in I\}\bigr).
$$
设
$$
       x_0=x,\qquad
       x_{n+1}=X_s(B L_p^{x_n})=x\omega^{m_s(x_n)}.
$$
本节证明严格递增的 $x_n$ 始终未达到扫描值。第 4 节给出越过任意较小记号的有限步数。更精确地，令 $\lambda=F_k(x,A,1)$，则
$$
          x_n<x_{n+1}<\lambda,\qquad
          X_s(B L_p^y)<\lambda\qquad(0<y<\lambda).
          \tag{5}
$$

证明中需要注意两个系数界。$p$ 在 $s$ 可见。沿 (4) 的触发路径，若指令从 $j$ 落到 $v\ge s$，它位于 $j$ 或其右侧。由[先前动作给出的界](tower-scan.zh-CN.md#5-先前动作给出的界)的见证论证，$j>s$ 上本次要用的每个控制次数都不超过 $x$；若 $v>s$ 收到高控制，它的旧首数也不超过 $x$。这些事实只对本次实际要用的地址成立。另一方面，第 6 节的参数估计给出
$$
           e(K_\kappa(D_v(\kappa)))\le e(x)\qquad (v\in I).
$$

记 $L=F_k(x,A,1)$。对 $0<y<L$，沿路径从右向左都有 $m_v(y)<L$。第一个增量为 $y$。低重放使用上述系数界和 $\varepsilon$ 数的算术闭性。收到高控制时，旧首数和 $\tau_v(y)$ 都小于 $L$，而
$$
                  D_v(y)<D_v(\kappa)\le A .
$$
由[区间性质](tower-order.zh-CN.md#3-主项增量)得到 $m_v(y)<L$。由此所有 $x_n<L$。

由于 $x\omega^{m_s(y)}>x$ 且随 $y$ 严格增加，$x_n$ 严格递增。这就得到 (5)。下节同时说明 $\lambda$ 是满足这一闭性且严格大于 $x$ 的最小记号。

## 4. 达到下界所需的有限步数

沿用上节记号，改用 $u$ 表示块首 $s$。用 $w$ 表示[打印列数](tower-standard.zh-CN.md#2-序数与森林的双向翻译)，允许输出根的高度为正。先说明三个大小事实。

1. 若 $a+z=b$，那么 $w(z)\le w(b)$。因为 $z$ 的各主项在结果中按顺序保留。对正的 $b$，$w(\log b),w(e(b))\le w(b)$。若首项没有底数原子，即 $e(b)=0$，则 $w(\log b)\le w(b)-1$。
2. 若 $b\ge\kappa=\Omega_k$，则 $w(K_\kappa(b))<w(b)$。对语法树归纳。低尾和的前面至少有一个高主项。读高原子时，其下标比它至少少一个结点。读普通高幂时，指数仍 $\ge\kappa$，对它用归纳假设和第 1 条。各参数最后只取其中一个。换层不改变列数。
3. 若 $Q$ 是单个主项，则 $Q=a\omega^\gamma$，$a$ 为底数原子或 1，且 $w(Q)=w(a)+w(\gamma)$。在第 0 层，$w(Q)=1$ 的唯一正主项是 1，而 $w(Q)=2$ 的唯一 $\varepsilon$ 数是 $\varepsilon_0$。以上均由打印规则直接得出。

现在写
$$
    x_0=x,\qquad r_h=m_u(x_{h-1}),\qquad
    x_h=x\omega^{r_h}\quad(h\ge1),\qquad
    \lambda=F_k(x,A,1) .
$$
$x_h$ 是严格增加的主项，$r_h\ge x_{h-1}$，$x_h\ge r_h$。证明
$$
          T<\lambda,\quad w(T)\le h
        \quad\Longrightarrow\quad
          x_h>T,\qquad r_h\ge T\quad(h\ge1).
          \tag{6}
$$
$h=0$ 只要求 $x_0>0$。对 $h$ 归纳。若 $T$ 有多个主项，则首项所占至多为 $h-1$。$x_{h-1}$ 严格大于首项且本身是主项，所以严格大于整个 $T$。若 $T=a\omega^\gamma$ 且 $a\le x$，则当 $\gamma=0$ 时立即成立。若 $\gamma>0$，则 $h\ge2$，$r_{h-1}\ge\gamma$，所以 $x_{h-1}\ge T$。

只剩 $d=e(T)>x$。此时 $x<d<\lambda$，$d,\lambda$ 在同一个第 $j$ 层，$j=\ell(e(x))$。有
$$
       P_d=P_{e(x)}+U,\qquad 0<U<S_{k,j+1}(A).
$$
这里 $h\ge2$，因为 $d$ 严格大于 $x$ 且与它同层，故有非空下标。$A>\kappa$，否则 $\lambda$ 是严格大于 $x$ 的第一个 $\varepsilon$ 数。取第 3 节中达到最大值 $A=D_v(\kappa)$ 的高控制 $v$。对 $U$ 换回第 $k$ 层，有
$$
             w(K_\kappa(S_{j+1,k}(U)))<w(U)\le w(d)-1 .
$$
由归纳假设，$y=x_{h-1}$ 超过这个低参数。由第 2 节的逐点估计 (3)，
$$
                     S_{k,j+1}(D_v(y))>U.
$$
又 $\tau_v(y)\ge y>e(x)$。若 $m_v(y)$ 按新下标计算，其起点原子至少为 $e(x)$。若恰停，则停在严格大于 $e(x)$ 的原子上，且其下标末主项至少为所加的量。这两种情况都使 $m_v(y)$ 的下标至少为 $P_{e(x)}+S_{k,j+1}(D_v(y))$。这里各量所在层为 $j$，因为 $m_v(y)<\lambda$ 且 $m_v(y)\ge y\ge x$。故 $r_h\ge m_v(y)>d$，而 $m_v(y)$ 自己是 $\varepsilon$ 数，故也超过 $T$。完成 (6)。

在**空打开串**中还有
$$
       T<\lambda,\quad w(T)\le h,\quad e(T)>0
          \quad\Longrightarrow\quad r_{h-1}\ge T .
       \tag{7}
$$
这里 $h\ge2$。若 $d=e(T)>x$，上段已证明所需低参数所占至多为 $h-2$。改取 $y=x_{h-2}$。当 $h>2$ 时仍有 $y>x$。当 $h=2$ 时 $d=\varepsilon_0$，故 $e(x)=0$。两种情况都保证 $y>e(x)$，于是同样的证明适用。

若 $0<d\le x$ 且 $T$ 是单个主项，写 $T=d\omega^\gamma$。$w(\gamma)\le h-2$。若 $\gamma=0$ 直接成立。否则 $h\ge3$，由 (6) 的 $r_{h-2}\ge\gamma$ 得 $x_{h-2}=x\omega^{r_{h-2}}\ge T$，这就够了。若 $T$ 有多个主项，可以直接对首项使用 (7) 并用多出的一步。因为 $r_i$ 是严格增加的主项，超过首项就超过整个和。这样证明了 (7)。

注意 (6) 特别给出，若 $x<\eta<\lambda$，代入 $T=\eta$ 可得 $x_{w(\eta)}>\eta$。故 $\eta$ 不可能满足对所有 $0<y<\eta$ 都有 $X_u(B L_p^y)<\eta$。这里无需外给任意无穷记号，只需在这些有限次迭代中取到第一个不再严格小于 $\eta$ 的值。
