module

import Dyadic.RankOne.RamStructTrial
public meta import Dyadic.RankOne.RamStructTrial
open Dyadic.RamRootFree.Trial

#guard sites.length == 30
#guard sites.all fun (p,u,v,d) => matchesSite p u v d
#guard (sites.foldl (fun acc (_,u,v,d) => acc + (read u v d).len) 0) == 450

#print axioms Stmt.length
#print axioms splitSlice
#print axioms read_contract
