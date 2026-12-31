import DnsEngine.Lemmas.Responder.Store.CutChange
import DnsEngine.Lemmas.Responder.Store.IsCut
import DnsEngine.Lemmas.Responder.Store.Remarked

/-! # The marks of the NS rows stay right

A row that is pushed can make its owner a cut, and then the marks of the rows at
or below it in that zone may be wrong (`MarkedBut`, `Marked.push`) until
`mark_cut` has set them (`mark_cut_spec`). `mark_cuts` sets the marks of a whole
zone (`mark_cuts_spec`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The marks are right in every zone but `w`, and but for the rows at or below `n` in the zones `zs`, if `n` is a cut there. -/
def MarkedBut (MI : responder.Memory M Z R B O S X) (w : Option Nat) (n : Dns.Name) (zs : List Nat) (s : responder.Server M Z R B O S X) : Prop :=
  Marked MI s fun k m => w = some k ∨ (k ∈ zs ∧ Dns.Name.AtOrBelow m n ∧ ∃ c ∈ cutsAt MI s k, Dns.Name.Equiv n c)

theorem markedBut_nil {w : Option Nat} {n : Dns.Name} {s : responder.Server M Z R B O S X} : MarkedBut MI w n [] s ↔ MarkedW MI w s := by
  simp only [MarkedBut, MarkedW, List.not_mem_nil, false_and, or_false]

/-- One more row, not yet marked: the marks at or below its owner in its zone may be wrong. -/
theorem MarkedBut.push {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} {row : responder.RecordRow} {x : Dns.RR} {zs : List Nat} (marked : MarkedBut MI w x.name zs s)
    (good : StoreGoodW MI w config s') (fresh : row.zone.val ∉ zs) (unmarked : row.cut = false) (view : PushView MI s s' row x) :
    MarkedBut MI w x.name (row.zone.val :: zs) s' := by
  have org := (orgOf_push MI view.zone_rows fun k zr _ => view.zone_origin k zr).1
  intro r mem isNs y read free
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have inUse := (zone_of_row MI good hj).1
  have before : ∀ k, k < (zoneRows MI s').length → k ≠ row.zone.val → cutsAt MI s' k = cutsAt MI s k := fun k hk ne => by
    rw [cutsAt_of MI s' hk, cutsAt_of MI s (view.zone_rows ▸ hk), org, view.zone_rrs, ite_eq_right (Ne.symm ne), List.append_nil]
  generalize (recordRows MI s')[j] = r at mem isNs read free inUse ⊢
  rw [view.record_rows, List.mem_append, List.mem_singleton] at mem
  rw [view.octets] at read
  rcases mem with old | rfl
  · by_cases here : r.zone.val = row.zone.val
    · have cuts : cutsAt MI s' r.zone.val = cutsOf (orgOf MI s r.zone.val) (zoneRRs MI s r.zone.val ++ [x]) := by
        rw [cutsAt_of MI s' inUse, org, view.zone_rrs, ite_eq_left here.symm]
      rw [cuts, cut_snoc ((mem_zoneRRs MI s _ y).mpr ?_) ?_ fun h => free (.inr ⟨by simp [here], h.1, cuts ▸ h.2⟩),
        ← cutsAt_of MI s (view.zone_rows ▸ inUse)]
      · exact marked r old isNs y read fun h => h.elim (fun h => free (.inl h)) fun h => fresh (here ▸ h.1)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem old
        exact ⟨i, hi, rfl, read⟩
      · rw [(rrOf_fields read).1, fin16_val, isNs, NS_val]; rfl
    · have same := before _ inUse here
      rw [same]
      exact marked r old isNs y read fun h => free (h.imp_right fun h => ⟨List.mem_cons_of_mem _ h.1, same ▸ h.2⟩)
  · obtain rfl := Option.some.inj (view.rr.symm.trans read)
    rw [unmarked]
    exact ⟨nofun, fun cut => absurd (.inr ⟨by simp, below_refl _, cut⟩) free⟩

/-- A walk that marks leaves the marks right that its verdicts give, for the cuts of the zones, which stay. -/
theorem Marked.of_walk (hlaw : DnsResponderArena.MemoryLawful MI) {s t : responder.Server M Z R B O S X}
    {verdict : responder.Server M Z R B O S X → responder.RecordRow → Option Bool → Prop} (but : (Nat → List Dns.Name) → Nat → Dns.Name → Prop)
    (cap : s.records_len.val ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (walk : DnsEffect.Responder.Store.Marks MI verdict s.records_len 0#usize s t)
    (right : ∀ u, Remarked MI s u → ∀ row ∈ recordRows MI s, ∀ mark, verdict u row mark →
      RowMarked (octetsOf MI s) (cutsAt MI s) (but (cutsAt MI s)) { row with cut := mark.getD row.cut }) :
    Remarked MI s t ∧ Marked MI t (but (cutsAt MI t)) := by
  obtain ⟨same, marked⟩ := marks_spec hlaw cap right walk
  have ⟨_, _, cuts, _⟩ := same.view.funs
  obtain ⟨_, rfl⟩ := same.kept
  exact ⟨same, by unfold Marked; rw [cuts]; exact marked⟩

/-- `mark_cut` sets the marks at or below a name in a zone, if the name is a cut there. -/
theorem mark_cut_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s t : responder.Server M Z R B O S X}
    {w : Option Nat} (good : StoreGoodW MI w config s) {z at_ : Usize} (inUse : z.val < (zoneRows MI s).length) {n : Dns.Name} {lim len : Nat}
    (named : NameAt (octetsOf MI s) lim at_.val len n) {zs : List Nat} (marked : MarkedBut MI w n (z.val :: zs) s)
    (h : responder.store.Server.mark_cut MI s z at_ = ok t) : Remarked MI s t ∧ MarkedBut MI w n zs t := by
  cases (DnsEffect.Responder.Store.mark_cut_effect MI s z at_ t).mp h with
  | noCut octets isCut =>
    have noCut := (is_cut_at MI hlaw good inUse octets named isCut).not.mp Bool.false_ne_true
    exact ⟨.refl, fun row mem isNs x read free => marked row mem isNs x read fun h => free (h.imp_right fun ⟨isIn, below, cut⟩ =>
      ⟨(List.mem_cons.mp isIn).resolve_left fun eq => noCut (eq ▸ cut), below, cut⟩)⟩
  | cut octets isCut walk =>
    have cut := (is_cut_at MI hlaw good inUse octets named isCut).mp rfl
    refine Marked.of_walk hlaw (fun cuts k m => w = some k ∨ (k ∈ zs ∧ Dns.Name.AtOrBelow m n ∧ ∃ c ∈ cuts k, Dns.Name.Equiv n c))
      good.sizes.records walk ?_
    intro u same row mem mark verdict isNs x read free
    obtain ⟨_, rfl⟩ := same.kept
    obtain ⟨y, ok⟩ := good.rows row mem
    obtain rfl := Option.some.inj (ok.rr.symm.trans read)
    -- what the walk reads of the row's owner
    have order : ∀ {o}, responder.store.Server.octets MI s = Result.ok o →
        (∀ b, zones.below o row.owner o at_ = Result.ok b → (b = true ↔ Dns.Name.AtOrBelow y.name n)) ∧
        ∀ b, zones.same_name o row.owner o at_ = Result.ok b → (b = true ↔ Dns.Name.Equiv y.name n) := fun {o} octets => by
      obtain ⟨_, octets', view⟩ := octets_ok MI hlaw s
      obtain rfl := DnsEffect.Lib.ok_inj (octets'.symm.trans octets)
      have owner := drop_of_nameAt _ view ok.owner
      have reads := drop_of_nameAt _ view named
      refine ⟨fun b h => ?_, fun b h => ?_⟩
      · obtain ⟨_, h', iff⟩ := DnsEngineNames.zones_below_rfc _ _ _ _ _ _ _ _ ok.owner.1 named.1 owner reads
        exact DnsEffect.Lib.ok_inj (h'.symm.trans h) ▸ iff
      · obtain ⟨_, h', iff⟩ := DnsEngineNames.zones_same_name_rfc _ _ _ _ _ _ _ _ ok.owner.1 named.1 owner reads
        exact DnsEffect.Lib.ok_inj (h'.symm.trans h) ▸ iff
    have old := marked row mem isNs y read
    cases verdict with
    | other notNs => exact old fun h => free (h.imp_right fun h => ⟨(List.mem_cons.mp h.1).resolve_left fun eq =>
        notNs ⟨UScalar.eq_of_val_eq eq, isNs⟩, h.2⟩)
    | elsewhere _ octets below =>
      exact old fun h => free (h.imp_right fun h => absurd (((order octets).1 _ below).mpr h.2.1) Bool.false_ne_true)
    | @below o b here octets below same =>
      show b = true ↔ _
      rw [(order octets).2 _ same, here.1]
      refine ⟨fun eq => cut.imp fun c hc => ⟨hc.1, eqv_trans eq hc.2⟩, fun isCut => ?_⟩
      rw [cutsAt_of MI s inUse] at cut isCut
      obtain ⟨⟨a, ha⟩, -⟩ := (mem_cutsOf_iff ..).mp cut
      exact eqv_trans (((mem_cutsOf_iff ..).mp isCut).2 a ha.mem ha.ns ha.below ha.ne_origin
        (below_congr (eqv_refl _) (eqv_symm ha.equiv) (((order octets).1 _ below).mp rfl))) ha.equiv

/-- `mark_cuts` sets the marks of a zone. -/
theorem mark_cuts_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s t : responder.Server M Z R B O S X}
    {w : Option Nat} (good : StoreGoodW MI w config s) {z : Usize} (inUse : z.val < (zoneRows MI s).length) (marked : MarkedW MI (some z.val) s)
    (h : responder.store.Server.mark_cuts MI s z = ok t) : Remarked MI s t ∧ MarkedW MI none t := by
  refine Marked.of_walk hlaw (fun _ k _ => none = some k) good.sizes.records ((DnsEffect.Responder.Store.mark_cuts_effect MI s z t).mp h) ?_
  intro u same row mem mark verdict isNs x read _
  obtain ⟨y, ok⟩ := good.rows row mem
  obtain rfl := Option.some.inj (ok.rr.symm.trans read)
  cases verdict with
  | other notNs => exact marked row mem isNs y read fun h => notNs ⟨UScalar.eq_of_val_eq (Option.some.inj h).symm, isNs⟩
  | ns here octets isCut =>
    rw [← same.view.funs.2.2.1, here.1]
    have good := same.good good
    obtain ⟨_, rfl⟩ := same.kept
    exact is_cut_at MI hlaw good inUse octets ok.owner isCut

end DnsResponderStore
