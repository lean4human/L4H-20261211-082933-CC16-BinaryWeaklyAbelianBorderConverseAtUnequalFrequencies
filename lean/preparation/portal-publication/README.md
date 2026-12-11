# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Binary converse for weakly abelian borders at unequal frequencies

## Original statement

    Let $w$ be a right-infinite word over $\{0,1\}$ satisfying the assumptions below. For a finite nonempty word $v$, the frequency of a letter $a$ is $|v|_a/|v|$, where $|v|_a$ counts occurrences of $a$ in $v$. A finite nonempty word is weakly abelian bordered if it has a nonempty proper prefix and a nonempty proper suffix with the same frequency of each letter. The two lengths may differ and the two pieces may overlap.
    
    Does there exist an integer $L\ge 0$ such that every factor of $w$ of length greater than $L$ is weakly abelian bordered? Equivalently, must $w$ have only finitely many distinct nonempty weakly abelian unbordered factors?

## Source or original work

    Émilie Charlier, Tero Harju, Svetlana Puzynina, and Luca Q. Zamboni, Abelian bordered factors and periodicity (2015). Section Three, Remark One after Theorem Two, PDF pages six and seven.

## Definitions and assumptions

    1. The word is bounded weakly abelian periodic with unequal letter frequencies. It admits a factorization $w=u v_1v_2\cdots$ into a finite, possibly empty prefix $u$ and consecutive nonempty blocks $v_i$. There is a common integer bound $B$ with $|v_i|\le B$ for every $i\ge 1$. For each $a\in\{0,1\}$ the ratio $|v_i|_a/|v_i|$ is a value $\rho_a$ independent of $i$, and $\rho_0\ne\rho_1$.
    
    2. Draw the graph of $w$ by joining successive vertices $(n,g_w(n))$, where $w[1..n]$ is its length-$n$ prefix and
    \[ g_w(n)=|w[1..n]|_1-|w[1..n]|_0, \qquad g_w(0)=0. \]
    There are rational numbers $\alpha,\beta_-,\beta_+$ such that the graph lies between the lines $y=\alpha x+\beta_-$ and $y=\alpha x+\beta_+$. Equivalently,
    \[ \alpha n+\beta_-\le g_w(n)\le \alpha n+\beta_+ \qquad\text{for every } n\ge 0. \]
    Both lines are visited with bounded gaps. There exist nonnegative integers $D_-$ and $D_+$ such that, for every integer $n\ge 0$, there are integers $i,j$ satisfying
    \[
    \begin{aligned}
     n\le i\le n+D_- &\qquad\text{and}\qquad g_w(i)=\alpha i+\beta_-,\\
     n\le j\le n+D_+ &\qquad\text{and}\qquad g_w(j)=\alpha j+\beta_+ .
    \end{aligned}
    \]
