# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An optimal 252-line support in the reduced four-qubit perp

## Original statement

    Work over the field $\mathbb F_2=\{0,1\}$ in $V_n=(\mathbb F_2^2)^n$. The points are the nonzero labels. For labels $u=(x_j,z_j)_{j=1}^n$ and $v=(x'_j,z'_j)_{j=1}^n$, the symplectic form is $B(u,v)=\sum_j(x_jz'_j+z_jx'_j)$. Let $\mathcal L_n$ be the family of isotropic lines $\{u,v,u+v\}$ with $u,v$ distinct and nonzero and $B(u,v)=0$.
    
    A label $v=(x_j,z_j)_{j=1}^n$ represents the canonical Pauli operator $P_v=\bigotimes_j i^{x_jz_j}X^{x_j}Z^{z_j}$, where $X$ flips a computational basis bit and $Z$ multiplies the basis state for a bit $b$ by $(-1)^b$. The symbol $I$ denotes the identity. For a context $D$ of commuting labels whose operators multiply to $\pm I$, define its sign bit $s(D)$ by $\prod_{q\in D}P_q=(-1)^{s(D)}I$. A binary assignment $f:V_n\setminus\{0\}\to\mathbb F_2$ gives $D$ the violation bit $e_D(f)=s(D)+\sum_{q\in D} f(q)$ in $\mathbb F_2$. The context is violated when this bit is $1$. The contextuality degree $d(C)$ of a family $C$ of such contexts is the minimum number of violations in $C$ over all binary assignments.
    
    For a nonzero pole $p\in V_n$, write $S_p=\{q\in V_n\setminus\{0\}:B(p,q)=0\}$ and let $C_p$ be the full perp line family $\{\ell\in\mathcal L_n:\ell\subseteq S_p\}$. The pole pencil is $A_p=\{\ell\in C_p:p\in\ell\}$, and the reduced perp line family is $B_p=C_p\setminus A_p$.
    
    An isotropic Fano plane is $F_U=U\setminus\{0\}$ for a three-dimensional subspace $U\le V_3$ with $B(a,b)=0$ for all $a,b\in U$. Its Fano lines are $\ell=L\setminus\{0\}$ for two-dimensional subspaces $L\le U$. An affine context is the four-point set $A=F_U\setminus\ell=U\setminus L$. Write $\mathcal A$ for the family of all such affine contexts, counted as distinct point sets.
    
    An embedded split Cayley hexagon of order two is represented by its line family $H\subseteq\mathcal L_3$, obtained by relabeling the points of the coordinate hexagon by a bijection on the 63 ambient points. The embedding is classical if, at every point, its incident lines lie together in a totally isotropic Fano plane, that is, the nonzero part of a three-dimensional subspace on which $B$ vanishes.
    
    In $V_4$, take $p=ZIII$, the label of $Z\otimes I^{\otimes 3}$, and write $\mathcal B=B_p$. Let $\pi:V_4\to V_3$ retain the last three qubits' labels. For a line $L$ let $\pi(L)$ be its pointwise image. The family $\mathcal B$ has 1260 lines and $d(\mathcal B)=4d(\mathcal L_3)=252$. For every $\ell\in\mathcal L_3$, exactly four lines $L\in\mathcal B$ have $\pi(L)=\ell$.
    
    Let $H$ be any classically embedded split Cayley hexagon, and let $f$ be a three-qubit assignment with violated lines exactly $H$ in $\mathcal L_3$. Assign each point $q$ of $\mathcal B$ the bit $f(\pi(q))$. The entire resulting violation set is $\{L\in\mathcal B:\pi(L)\in H\}$. It consists of 252 three-point contexts on 126 participating points, each of which occurs in six contexts. There is no incidence isomorphism between this set and the set of affine contexts in $\mathcal A$ violated by $f$. Here an incidence isomorphism would consist of bijections of the participating point sets and of the context sets that preserve membership in both directions.
    
    In the coordinate model, lift a point to $(x_1,x_2,x_3,z_1,z_2,z_3,\sum_j x_jz_j)$. For distinct points of an isotropic line with lifts $a$ and $b$, put $M_{ij}=a_i b_j+a_j b_i$ in $\mathbb F_2$. The coordinate hexagon consists of the isotropic lines admitting a pair with $M_{62}=M_{17}$, $M_{13}=M_{72}$, $M_{24}=M_{37}$, $M_{35}=M_{74}$, $M_{46}=M_{57}$, $M_{51}=M_{76}$ and $M_{14}+M_{25}+M_{36}=0$.

## Source or original work

    The cited manuscript, version 5.

## Definitions and assumptions

    The pole is the fixed leading Z label, its pencil is deleted and the lifted assignment gives both lifts of a point the same bit. The support comparison uses the same base assignment on the affine geometry.
