import SplitCounts

open PorsModel

attribute [local irreducible] PorsCdf.count PorsModel.tree

theorem MixedFrontier.canonicalRetry95 :
    cost (tree 8 16) 8 16 95 = 383848 :=
  (SplitCounts.exactTries 95 (by decide) (by decide)).trans
    (show SplitCounts.tries 95 = 383848 by decide)

#print axioms MixedFrontier.canonicalRetry95
