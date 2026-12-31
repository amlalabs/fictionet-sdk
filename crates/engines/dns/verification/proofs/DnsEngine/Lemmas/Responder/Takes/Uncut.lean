import DnsEngine.Effect.Lib.Climb
import DnsEngine.Lemmas.Responder.Names.StrictlyBelow
import DnsEngine.Lemmas.Responder.Store.Remarked

/-! # A zone without a cut

The NS rows of a first zone are at its origin, so it has no cut there, and marking the rows at its cuts returns. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsResponderTakes

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The octets of `s` have the name `n` at `at_`. -/
def Spelled (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (n : Dns.Name) (at_ : Usize) : Prop :=
  ∃ limit length, NameAt (octetsOf MI s) limit at_.val length n

/-- Zone 0 of `s` is at `n`, and so is each NS row. -/
structure Uncut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (n : Dns.Name) : Prop where
  fits : s.records_len.val ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  zone : ∃ zr, responder.store.Server.zone MI s 0#usize = ok zr ∧ Spelled MI s n zr.origin
  rows : ∀ row ∈ recordRows MI s, row.kind = responder.store.NS → Spelled MI s n row.owner

variable {s t : responder.Server M Z R B O S X} {n : Dns.Name}

/-- No name `n` is at a cut. -/
theorem Uncut.is_cut (uncut : Uncut MI s n) (hlaw : DnsResponderArena.MemoryLawful MI) {x : Slice U8} {at_ : Usize} {rest : Dns.Bytes}
    (valid : n.Valid) (here : (x.val.drop at_.val).map (fun c : U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    responder.store.Server.is_cut MI s 0#usize x at_ = ok false := by
  obtain ⟨zr, zone, _, _, origin⟩ := uncut.zone
  obtain ⟨o, octets, wire⟩ := octets_ok MI hlaw s
  have origin := drop_of_nameAt o wire origin
  refine (is_cut_effect ..).mpr (.noCut ((cut_of_effect ..).mpr ⟨zr, zone, Fold.of_all (by scalar_tac) (fun i lt => ?_) _ _ le_rfl⟩))
  obtain ⟨_, read⟩ := record_ok_row MI hlaw s uncut.fits i lt
  by_cases ns : (((recordRows MI s)[i.val].zone = 0#usize) && ((recordRows MI s)[i.val].kind = responder.store.NS)) = true
  · obtain ⟨_, _, owner⟩ := uncut.rows _ (List.getElem_mem _) (by simp only [Bool.and_eq_true, decide_eq_true_eq] at ns; exact ns.2)
    have owner := drop_of_nameAt o wire owner
    obtain ⟨above, isAbove, strict⟩ := DnsResponderNames.strictly_below_rfc o o _ zr.origin _ _ _ _ valid valid owner origin
    obtain rfl : above = false := Bool.eq_false_iff.mpr fun yes => (strict.mp yes).2 (eqv_refl _)
    obtain ⟨_, below, _⟩ := DnsEngineNames.zones_below_rfc x o at_ _ _ _ _ _ valid valid here owner
    exact .notCut read ns octets isAbove below (by simp)
  · exact .other read ns

/-- Marking the rows at the cut `n` does nothing, since it is none. -/
theorem Uncut.mark_cut (uncut : Uncut MI s n) (hlaw : DnsResponderArena.MemoryLawful MI) {owner : Usize} (named : Spelled MI s n owner) :
    responder.store.Server.mark_cut MI s 0#usize owner = ok s := by
  obtain ⟨o, octets, wire⟩ := octets_ok MI hlaw s
  obtain ⟨_, _, named⟩ := named
  exact (mark_cut_effect ..).mpr (.noCut octets (uncut.is_cut hlaw named.1 (drop_of_nameAt o wire named)))

/-- Other record rows whose NS rows are at `n`. -/
theorem Uncut.other (uncut : Uncut MI s n) {rs : R} {records_len : Usize}
    (fits : records_len.val ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst rs).length)
    (rows : ∀ row ∈ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst rs).take records_len.val,
      row.kind = responder.store.NS → Spelled MI s n row.owner) :
    Uncut MI { s with records_len, arenas := { s.arenas with records := rs } } n :=
  ⟨fits, uncut.zone, rows⟩

/-- Marking the rows of the zone returns, and changes nothing but marks. -/
theorem Uncut.mark_cuts (uncut : Uncut MI s n) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∃ t, responder.store.Server.mark_cuts MI s 0#usize = ok t ∧ Remarked MI s t := by
  have ⟨t, walk⟩ := DnsEffect.Lib.climb (n := s.records_len.val) (motive := fun i => ∀ u : responder.Server M Z R B O S X,
      u.records_len = s.records_len → Uncut MI u n → ∃ t, Marks MI (MarkCuts.Verdict MI 0#usize) s.records_len i u t) (by scalar_tac)
    (fun _ past u _ _ => ⟨u, .done past⟩) (fun i next lt succ rest u same uncut => by
      have inUse : i.val < u.records_len.val := by rw [same]; exact lt
      obtain ⟨inside, read⟩ := record_ok_row MI hlaw u uncut.fits i inUse
      by_cases ns : (recordRows MI u)[i.val].zone = 0#usize ∧ (recordRows MI u)[i.val].kind = responder.store.NS
      · obtain ⟨_, _, owner⟩ := uncut.rows _ (List.getElem_mem inside) ns.2
        obtain ⟨o, octets, wire⟩ := octets_ok MI hlaw u
        have isCut := uncut.is_cut hlaw owner.1 (drop_of_nameAt o wire owner)
        obtain ⟨view, back, arena⟩ := hlaw.records u.arenas.records
        have fits := uncut.fits
        rw [listOf_ok _ _ _ arena.as_ref] at fits
        obtain ⟨_, write, -⟩ := Library.ok_of_spec (Slice.update_spec view i { (recordRows MI u)[i.val] with cut := false }
          (by simp only [Slice.length]; omega))
        have set := (set_row_effect ..).mpr (.mk arena.as_mut write)
        obtain ⟨rs, eq, rows⟩ := set_row_spec MI hlaw set
        rw [eq] at set
        obtain ⟨t, walk⟩ := rest { u with arenas := { u.arenas with records := rs } } same
          (uncut.other (by rw [rows, List.length_set]; exact uncut.fits) fun row mem isNs => by
            rw [rows, List.take_set] at mem
            rcases List.mem_or_eq_of_mem_set mem with old | rfl
            exacts [uncut.rows row old isNs, ⟨_, _, owner⟩])
        exact ⟨t, .next lt (.mark read (.ns ns octets isCut) set) succ walk⟩
      · obtain ⟨t, walk⟩ := rest u same uncut
        exact ⟨t, .next lt (.pass read (.other ns)) succ walk⟩) 0#usize s rfl uncut
  exact ⟨t, (mark_cuts_effect ..).mpr walk, (marks_spec (P := fun _ => True) hlaw uncut.fits (fun _ _ _ _ _ _ => trivial) walk).1⟩

end DnsResponderTakes
