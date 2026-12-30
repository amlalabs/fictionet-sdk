import DnsEngine.Effect.Responder.Resolve.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Returns.Follow
import DnsEngine.Lemmas.Responder.Lookup.Start

/-! # The lookup of every RRset returns

`lookup` runs `follow` again only for a higher TYPE than before, so it ends. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderEchoed DnsResponderLookup
open DnsEffect.Responder.Resolve (isOne Lookup.Walk lookup_effect)
open DnsEffect.Responder.Store (Fold NextType.Step next_type_effect next_type_above)

set_option autoImplicit false

namespace DnsResponderLookupReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

theorem next_type_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (good : StoreGood MI config s)
    (kind : U16) : ∃ next, responder.store.Server.next_type MI s kind = ok next := by
  obtain ⟨next, walk⟩ := Fold.returns (step := NextType.Step MI s kind) (out := id) (n := s.records_len.val) (by scalar_tac)
    (fun i _ lt => by
      obtain ⟨_, _, read, _⟩ := row_view MI hlaw (good.toW MI none) i lt
      exact ⟨_, .mk read⟩) s.records_len.val 0#usize none (by simp)
  exact ⟨next, (next_type_effect ..).mpr walk⟩

private theorem walk_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {t : S} {len : Usize}
    {st : Slice U8} {n : Dns.Name} (good : StoreGood MI config s) (valid : n.Valid)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st) (isLength : len.val = n.flat.length)
    (sameLength : ∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 → st.length = st0.length)
    (atFront : Dns.Wire.At (wireOf (st.val.take len.val)) 0 n.flat) (opt : Bool) (asked : responder.read.Asked)
    (first any : responder.write.AnyAnswer) (ask : responder.Ask) (tried : U16) :
    ∃ r s' rp', Lookup.Walk MI (echoReply opt responder.write.NOERROR len asked first) ask (staged0 s t) any tried r s' rp' := by
  obtain ⟨good, empty, named⟩ := DnsResponderLookupDone.lookup_start MI good valid view isLength sameLength atFront opt asked any
  obtain ⟨r, s1, _, follow⟩ := follow_returns hlaw (DnsResponderLookupNegative.AInv.start good empty).toInv named ask
  cases r with
  | Ok _ => exact ⟨_, _, _, .found follow⟩
  | Err =>
  by_cases one : asked.kind = responder.resolve.ANY ∧ isOne first = true
  case neg => exact ⟨_, _, _, .full follow fun isAny isOne => (one ⟨isAny, isOne⟩).elim⟩
  obtain ⟨_, same, long, -⟩ := (DnsResponderUndecoded.store_ready MI config _ good).stage
  obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans same)
  have kept := (echoed_moves hlaw (storeGood_rowsShort MI hlaw good) view (by omega) valid isLength follow).1.keeps
  have good := kept.frame.good good
  obtain ⟨next, isNext⟩ := next_type_returns hlaw good tried
  cases next with
  | none => exact ⟨_, _, _, .full follow fun _ _ => isNext⟩
  | some kind =>
    have above := next_type_above isNext
    obtain ⟨_, view, -, front⟩ := kept.stage view
    obtain ⟨_, _, _, rest⟩ := walk_returns hlaw good valid view isLength (fun _ same => by rw [view, ok.injEq] at same; rw [same])
      (front ▸ atFront) opt asked first (.One (some kind)) ask kind
    exact ⟨_, _, _, .again follow one.1 one.2 isNext rest⟩
termination_by U16.max - tried.val
decreasing_by scalar_tac

/-- `lookup` returns from the reply that echoes the question. -/
theorem lookups (hlaw : DnsResponderArena.MemoryLawful MI) : LookupReturns MI (StoreGood MI) := by
  intro _ _ ask _ _ _ _ opt asked any good valid view isLength sameLength atFront
  obtain ⟨_, _, _, walk⟩ := walk_returns hlaw good valid view isLength sameLength atFront opt asked any any ask 0#u16
  exact ⟨_, _, _, (lookup_effect ..).mpr walk⟩

end DnsResponderLookupReturns
