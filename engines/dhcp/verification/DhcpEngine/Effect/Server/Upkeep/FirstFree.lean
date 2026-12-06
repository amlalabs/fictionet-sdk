import FictionetEngineDhcp.Groups.server_upkeep_Server_first_free
import Library

/-! # `upkeep::Server::first_free`, the one place proofs read it

`first_free pool`: reads `self.arenas.places` and calls
`places::take pl self.heads pool`.

Form: one outcome (`taken`). `first_free_effect` states a run as
`FirstFreeRun` and is the only proof that unfolds
`server.upkeep.Server.first_free`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J : Type}

/-- A run of `upkeep::Server::first_free`. -/
inductive FirstFreeRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) : Option U32 → Prop
  | taken {pl : Slice server.places.Place} {r : Option U32}
      (view : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.arenas.places = ok pl)
      (took : server.places.take pl s.heads pool = ok r) :
      FirstFreeRun inst s pool r

theorem FirstFreeRun.det {inst : server.Memory M B O D Pl J} {s : server.Server M B O D Pl J}
    {pool : Usize} {a b : Option U32}
    (ha : FirstFreeRun inst s pool a) (hb : FirstFreeRun inst s pool b) : a = b := by
  match ha, hb with
  | .taken (view := v1) (took := t1) .., .taken (view := v2) (took := t2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    exact Library.ok_inj (t1.symm.trans t2)

/-- The effect lemma of `upkeep::Server::first_free`. -/
theorem first_free_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (r : Option U32) :
    server.upkeep.Server.first_free inst s pool = ok r ↔ FirstFreeRun inst s pool r := by
  unfold server.upkeep.Server.first_free
  constructor
  · intro h
    obtain ⟨pl, hv, ht⟩ := Library.bind_eq_ok.1 h
    exact .taken hv ht
  · intro hr
    match hr with
    | .taken (view := hv) (took := ht) .. => rw [hv, bind_ok, ht]

end DhcpServerUpkeep
