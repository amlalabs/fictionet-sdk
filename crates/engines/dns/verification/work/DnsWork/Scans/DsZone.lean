import DnsWork.Scans.CutOf
import FictionetEngineDnsCounted.responder_resolve_Server_ds_zone_loop

/-! # The work of `ds_zone`

For a query of TYPE DS, one look in each zone for a cut above the name. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

counted_work responder.resolve.Server.at_cut {m : Nat}
  (named : ∀ stage, MemoryInst.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok stage → Ends stage «at».val m)

/-- All zones may be searched. -/
theorem responder.resolve.Server.ds_zone.search {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) (best : Usize) (qtype : U16) {a : Usize}
    (named : ∀ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage → Ends stage a.val 255) :
    Bounded (responder.resolve.Server.ds_zone MI s best qtype a) (s.zones_len.val * (s.records_len.val * 3980 + 1289) + 1283) := by
  have turns (stage : Slice U8) (here : Ends stage a.val 255) (cls : U16) :
      Bounded (responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config s.arenas.zones
        s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch best a stage cls 0#usize)
        (s.zones_len.val * (s.records_len.val * 3980 + 1289)) := by
    refine (Bounded.scan (turns := fun _ : Unit => responder.resolve.Server.ds_zone_loop MI _ _ _ _ _ _ _ _ _ _ _ _ best a stage cls)
      (fun _ outer left fits go => ?_) () 0#usize).mono le_rfl
    replace go inside := go inside ()
    rw [responder.resolve.Server.ds_zone_loop]
    bound_done
  unfold responder.resolve.Server.ds_zone
  bound_done

/-- No zone is searched unless the query is for the DS records of the zone's origin. -/
theorem responder.resolve.Server.ds_zone.short {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (best : Usize) (qtype : U16) {a : Usize}
    (named : ∀ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage → Ends stage a.val 255)
    (elsewhere : qtype = responder.store.DS → ∀ stage child o, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage →
      fictionet_engine_dns.responder.store.Server.zone MI s best = ok child → fictionet_engine_dns.responder.store.Server.octets MI s = ok o →
      fictionet_engine_dns.zones.same_name o child.origin stage a ≠ ok true) :
    Bounded (responder.resolve.Server.ds_zone MI s best qtype a) 1290 := by
  unfold responder.resolve.Server.ds_zone
  bound_walk
  · subst_vars
    exact (elsewhere (UScalar.eq_of_val_eq (by simp_all)) _ _ _ (by assumption) ((responder.store.Server.zone.erase ..).mpr ⟨_, by assumption⟩)
      ((responder.store.Server.octets.erase ..).mpr ⟨_, by assumption⟩) ((zones.same_name.erase ..).mpr ⟨_, by assumption⟩)).elim
  all_goals bound_prep
  all_goals scalar_tac

end fictionet_engine_dns.Counted
