import DnsEngine.Effect.Responder.Resolve.Node
import DnsEngine.Effect.Responder.Resolve.AnsweredType
import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk2
import DnsEngine.Lemmas.Responder.Lookup.Misc.Ttl
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Lemmas.Responder.Names.Selects

/-! # The authority section of a complete answer (RFC 2308 3, RFC 1034 4.3.2 step 3b)

* `node_sel`: `node` completing the answer at a name that owns a row of the
  zone the QTYPE selects ends with `additional`: the authority section stays
  empty (RFC 1034 4.3.2 step 3a), so the negative SOA only comes with no
  such row (RFC 2308 2.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupAuth


variable {M Z R B O S X : Type}

section Node

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}

/-- A row of zone `z`, at or after row `i`, owned by `m`, of a TYPE the QTYPE
selects. -/
def SelFrom (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (m : Dns.Name) (i : Nat) : Prop :=
  ∃ (j : Nat) (hj : j < (recordRows MI s).length), i ≤ j ∧ ∃ y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧ ((recordRows MI s)[j]'hj).zone = z ∧
    Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val ∧ Dns.Name.Equiv y.name m

/-- A selected row past row `i` that is not row `i` is past row `i + 1`. -/
theorem selFrom_next {s : responder.Server M Z R B O S X} {z : Usize} {qtype : U16} {m : Dns.Name}
    {i : Nat} (hil : i < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i]'hil) = some y)
    (hno : ¬ (((recordRows MI s)[i]'hil).zone = z ∧
      Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i]'hil).kind.val ∧ Dns.Name.Equiv y.name m))
    {added : I32} (h : added ≠ 0#i32 ∨ SelFrom MI s z qtype m i) : added ≠ 0#i32 ∨ SelFrom MI s z qtype m (i + 1) := by
  rcases h with h0 | ⟨j, hj, hij, hy'⟩
  · exact Or.inl h0
  · right
    refine ⟨j, hj, ?_, hy'⟩
    rcases Nat.lt_or_ge i j with hlt | hge
    · omega
    · exfalso
      have e : j = i := by omega
      subst e
      obtain ⟨y', hy'', hjz, hsm⟩ := hy'
      have : y' = y := by rw [hy, Option.some.injEq] at hy''; exact hy''.symm
      subst this
      exact hno ⟨hjz, hsm⟩

/-- `node`'s walk over the zone rows (`Node.Walk`, either of its two loops)
completing the answer, with a row of zone `z` the QTYPE selects owned by `m`
at or after row `i` or a record already added: the authority section stays
empty. -/
theorem node_walk_sel (hlaw : DnsResponderArena.MemoryLawful MI) (z at_ : Usize) (qtype : U16) (m : Dns.Name)
    (hmv : m.Valid) (fresh : Bool) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {added : I32} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp') :
    Inv MI config held .Answer s rp → DnsResponderLookupExact.StagedName MI s rp at_ m → 0 ≤ added.val →
      (added ≠ 0#i32 ∨ SelFrom MI s z qtype m i.val) →
      r = .Ok .Done → ∀ L, Built MI s' rp' L → L.ns = [] := by
  induction w with
  | @pass s s' rp rp' added i i1 row res cell step rest ih =>
    intro hI hm hp hsel
    have hi : i.val < s.records_len.val := by cases cell <;> assumption
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) i hi
    refine ih hI hm hp ?_
    rw [step]
    refine selFrom_next MI hil hrow.rr ?_ hsel
    cases cell with
    | untaken lt read selects untaken =>
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
      rw [hsb, ok.injEq] at selects; subst selects
      rintro ⟨hz', hs', -⟩
      simp [hz', hsbv.mpr hs'] at untaken
    | taken lt read selects taken octets view owner =>
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      rw [hoc, ok.injEq] at octets; subst octets
      obtain ⟨tail, htail⟩ := drop_of_at (hm _ view)
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc _ _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) htail
      rw [hcb1, ok.injEq] at owner; subst owner
      rintro ⟨-, -, he⟩
      exact absurd (hcv.mpr he) (by simp)
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    intro hI hm hp _
    have hi : i.val < s.records_len.val := by cases cell; assumption
    have hp1 : 0 ≤ added1.val := by omega
    have hne1 : added1 ≠ 0#i32 := fun he => by
      rw [he] at count; have h0 : (0#i32 : I32).val = 0 := rfl; omega
    cases put with
    | add isFresh add =>
      have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
      exact ih (_hadd.on_ok _ rfl).1 (DnsResponderLookupExact.StagedName.moves MI hlaw hm _hadd.moves) hp1
        (Or.inl hne1)
    | once notFresh once =>
      obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi once
      have hmv1 := add_once_moves MI hlaw rp.staged.val _ s rp i le_rfl (stageLen_of MI hlaw s).choose_spec once
      exact ih (hadd rfl) (DnsResponderLookupExact.StagedName.moves MI hlaw hm hmv1) hp1 (Or.inl hne1)
  | full cell put => intro _ _ _ _ h; cases h
  | @nodata s s1 rp rp1 i r0 past neg =>
    intro hI _ _ hsel
    exfalso
    rcases hsel with h0 | ⟨j, hj, hij, -⟩
    · exact h0 rfl
    · rw [recordRows_length MI (hI.good.toW MI none)] at hj; omega
  | @answered s s1 rp rp1 added i r0 past some addl =>
    intro hI _ _ _ hr L hb
    have hr0 : r0 = .Ok () := by
      cases r0 with
      | Ok u => rfl
      | Err e => simp [DnsEffect.Responder.Resolve.doneOr] at hr
    obtain ⟨L0, hR102⟩ := hI.rows; have hb0 := hR102.built
    rw [(DnsResponderLookupSets.additional_keeps MI hlaw hI addl hr0 L0 hb0 L hb).2]
    exact hR102.isOpen.1

/-- `node` completing the answer at a name `m` that owns a row of zone `z` of
a TYPE the QTYPE selects: the authority section stays empty. -/
theorem node_sel (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp) (z at_ len : Usize) (m : Dns.Name)
    (hmv : m.Valid) (hm : DnsResponderLookupExact.StagedName MI s rp at_ m) (hsel : SelFrom MI s z rp.qtype m 0)
    {s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns = [] := by
  have hselW : ∀ {w}, responder.resolve.Server.answered_type MI s rp z at_ = ok w →
      SelFrom MI s z w m 0 := by
    intro w answered
    match (DnsEffect.Responder.Resolve.answered_type_effect MI s rp z at_ w).mp answered with
    | .keep .. => exact hsel
    | .empty .. => exact hsel
    | .first (st := st) (i := i) (row := row) (view := view) (scan := scan) (read := read) .. =>
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st view)
      obtain ⟨hil, y, hfas⟩ := first_at_some MI hlaw hI.good z st at_ none m rest hmv hrest i scan
      obtain ⟨_, -, hrec, -⟩ := row_view MI hlaw (hI.good.toW MI none) i hfas.in_records
      rw [hrec, ok.injEq] at read; subst read
      exact ⟨i.val, hil, Nat.zero_le _, y, hfas.rr_eq, hfas.zone_eq, Or.inl rfl, hfas.name_equiv⟩
  match (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len _ s' rp').mp h with
  | .noCname (w := w) (answered := answered) (walk := walk) .. =>
    exact node_walk_sel MI hlaw z at_ w m hmv _ walk hI hm DnsResponderLookupSets.i32_zero_pos
      (Or.inr (hselW answered)) rfl
  | .data (w := w) (answered := answered) (walk := walk) .. =>
    exact node_walk_sel MI hlaw z at_ w m hmv _ walk hI hm DnsResponderLookupSets.i32_zero_pos
      (Or.inr (hselW answered)) rfl

end Node

end DnsResponderLookupAuth

