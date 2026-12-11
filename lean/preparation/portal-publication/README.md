# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum payoff discrepancy between friendly and antagonistic subtraction games

## Original statement

    For each positive integer $m$, determine how large the absolute payoff discrepancy can be when both players switch from friendly tie-breaking to antagonistic tie-breaking, among all subtraction sets whose largest element equals $m$.
    
    Write $o_X(h)=(o_X^1(h),o_X^2(h))$ for the pair of cumulative payoffs under convention $X$, with the starting player first, and define
    $$\delta_S^i(h)=o_{\mathrm{AvA}}^i(h)-o_{\mathrm{FvF}}^i(h)\qquad(i\in\{1,2\}).$$
    Determine the extremal function
    $$D(m)=\sup\{\lvert\delta_S^i(h)\rvert : S\subseteq\{1,\ldots,m\},\ m\in S,\ h\in\mathbb{N}_0,\ i\in\{1,2\}\},$$
    allowing the value $+\infty$.
    
    For the formal solution, give a computable function determining $D(m)$ for every $m\geq 1$, with proof of its correctness. The function returns a nonnegative integer in the finite case and an unboundedness marker in the infinite case. A finite answer $b$ must bound every discrepancy in the displayed set and be attained by some permitted ruleset, heap and player. An infinite answer must establish that for every $B\in\mathbb{N}_0$ there is a permitted ruleset, heap and player with discrepancy greater than $B$.

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, and Divya Murali. Tie-breaking in self interest cumulative subtraction games. arXiv preprint 2510.24280, version two, January 2026. Section Six, page twelve, Problem One. The discrepancy is defined in Section One, subsection One dot One, page three, and the outcome function is Definition Two on pages four and five.

## Definitions and assumptions

    Let $\mathbb{N}_0=\{0,1,2,\ldots\}$. A ruleset is a nonempty finite set $S$ of positive integers. Starting from one heap of size $h\in\mathbb{N}_0$, the two players alternate taking an amount $s\in S$ with $s\leq h$ and adding it to their own cumulative payoff. Each player maximizes their own payoff.
    
    The friendly convention $\mathrm{FvF}$ resolves ties in the current player's maximum payoff by maximizing the other player's payoff. The antagonistic convention $\mathrm{AvA}$ resolves such ties by minimizing the other player's payoff. The two players commit to their convention throughout play.
    
    For $X\in\{\mathrm{FvF},\mathrm{AvA}\}$ the outcomes are defined by backward induction. If no move is legal, $o_X(h)=(0,0)$. Otherwise form the candidate pairs
    $$C_X(h)=\{(s+o_X^2(h-s),\ o_X^1(h-s)):s\in S,\ s\leq h\}.$$
    Select a pair having maximal first coordinate. Among these pairs select the largest second coordinate for the friendly convention or the smallest second coordinate for the antagonistic convention. This is the symmetric specialization of the outcome function in the paper's Definition 2. The coordinates switch roles at every move. The largest element of the ruleset is fixed at $m$, and the heap size is unrestricted.
