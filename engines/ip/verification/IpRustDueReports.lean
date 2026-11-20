import IpRustExpiry
import IpRustReport6
import IpTickLeast
import IpRustLinksRemove

/-! # The reports of a tick: the engine's picks and `due_reports`

A tick removes the due reassemblies and raises their Time Exceeded reports
(`IpSpec.tickWith`, `IpTickLeast.lean`). The spec's drain picks a source for
each report; the engine's pick is `error_source`, which reads only the
configuration and the report.

* `pickOf`, `slotPicks`, `duePicks`: the engine's reports of the due
  reassemblies of a chain, each with the engine's source.
* `pick_spec`: the pick is `error_source`'s and the spec's
  (`IpSpec.Picked`), of the report's family.
* `error_goes_raised`: `error_goes` is `IpSpec.goes` with that pick, and the
  octets are the queued message's charge (`1 + IcmpOutgoing.storage`).
* `duePicks_fst`, `duePicks_picked`: the reports are `Machine.tick`'s
  `errors` and the picks are the spec's.
* `SlotOk`: a held reassembly as `Rel` gives it; `raised_le_slots`: the
  messages of the due reports take no more than the due reassemblies held
  (so the sums `tick_reports` forms cannot overflow).
* `due_reports_loop_spec`, `due_reports_spec`: `due_reports` returns the
  count and charge of the messages `IpSpec.raised` queues, and the charge
  of the due reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section DueReports

variable {B : Type} (bytes : B → List U8)

/-- The IPv4 quote rule of `quote` (`quoteFor4`). -/
def quoteRule (quote : engine.Quote) : List UInt8 → List UInt8 := fun d => quoteFor4 d quote

theorem quoteRule_ok (quote : engine.Quote) : IpSpec.QuoteOk (quoteRule quote) := by
  intro d
  refine ⟨(quoteFor4_quoted d quote).1, (quoteFor4_quoted d quote).2, ?_⟩
  have := quoteFor4_length_le d quote
  simp only [quoteRule]
  omega

open Classical in
/-- The source the engine picks for a report, as the spec reads it (what
`error_source` returns; it returns on every report, `pick_spec`). -/
noncomputable def pickOf {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) : Option (List UInt8) :=
  if h : ∃ o, engine.Ip.error_source inst s r = ok o then h.choose.map addr else none

theorem pickOf_eq {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) (o : Option fictionet_core.net.header.Address)
    (h : engine.Ip.error_source inst s r = ok o) : pickOf inst s r = o.map addr := by
  unfold pickOf
  split
  · next ex => rw [← Result.ok_injective (h.symm.trans ex.choose_spec)]
  · next no => exact absurd ⟨o, h⟩ no

open Classical in
/-- The report of a reassembly due at `now`, with the engine's pick; none for
one not due or with no report. -/
noncomputable def slotPicks {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now : Nat) (r : engine.Reassembly B) : List IpSpec.PickedReport :=
  if r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key) ≤ now then
    if h : ∃ rep, engine.expiry_report inst.corecloneCloneInst r = ok (some rep) then
      [(reportView bytes h.choose, pickOf inst s h.choose)]
    else []
  else []

/-- A due reassembly with report `rep` gives that report and its pick; any
other gives none. -/
theorem slotPicks_eq {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now : Nat) (r : engine.Reassembly B) (o : Option (engine.Report B))
    (h : engine.expiry_report inst.corecloneCloneInst r = ok o) :
    slotPicks bytes inst s now r =
      if r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key) ≤ now then
        (o.map (fun rep => (reportView bytes rep, pickOf inst s rep))).toList
      else [] := by
  unfold slotPicks
  split
  · split
    · next ex =>
      have e := Result.ok_injective (h.symm.trans ex.choose_spec)
      rw [e]; rfl
    · next no =>
      cases o with
      | none => rfl
      | some rep => exact absurd ⟨rep, h⟩ no
  · rfl

/-- The reports of the due reassemblies of `xs`, in order, with the
engine's picks. -/
noncomputable def duePicks {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now : Nat) : List (engine.Reassembly B) → List IpSpec.PickedReport
  | [] => []
  | r :: rs => slotPicks bytes inst s now r ++ duePicks inst s now rs

/-- The pick reads only the configuration. -/
theorem pickOf_config {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s' : engine.Ip B Q S F H) (h : s'.config = s.config) (r : engine.Report B) :
    pickOf inst s' r = pickOf inst s r := by
  have e : engine.Ip.error_source inst s' r = engine.Ip.error_source inst s r := by
    unfold engine.Ip.error_source; rw [h]
  by_cases hx : ∃ o, engine.Ip.error_source inst s r = ok o
  · obtain ⟨o, ho⟩ := hx
    rw [pickOf_eq inst s' r o (e.trans ho), pickOf_eq inst s r o ho]
  · have hx' : ¬ ∃ o, engine.Ip.error_source inst s' r = ok o := by rw [e]; exact hx
    unfold pickOf
    simp [hx, hx']


/-- The engine's pick for a report raised under `Rel` whose invoking packet
holds its fixed header: `error_source` returns it, it is of the report's
family, and it is the spec's (a valid source, or none when none is). -/
theorem pick_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (hin : HeldIn bytes r.invoking)
    (long : (if r.ipv6 then 40 else 16) ≤ (held bytes r.invoking).length) :
    ∃ o, engine.Ip.error_source inst s r = ok o ∧ pickOf inst s r = o.map addr ∧
      (∀ a, o = some a → isV6 a = r.ipv6) ∧
      (∀ a, pickOf inst s r = some a →
        IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a) ∧
      (pickOf inst s r = none → ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a) := by
  cases hv : r.ipv6 with
  | false =>
    obtain ⟨o, ho, hc⟩ := error_source4_spec bytes inst s m rel r hv
    have po : pickOf inst s r = o.map addr := pickOf_eq inst s r o ho
    refine ⟨o, ho, po, ?_, ?_, ?_⟩
    · intro a e; subst e; obtain ⟨x, rfl, -⟩ := hc; rfl
    · intro a e
      rw [po] at e
      cases o with
      | none => simp at e
      | some b => obtain ⟨x, rfl, valid⟩ := hc; simp [addr] at e; rw [← e]; exact valid
    · intro e
      rw [po] at e
      cases o with
      | none => exact hc
      | some b => simp at e
  | true =>
    simp only [hv, ↓reduceIte] at long
    obtain ⟨o, ho, hc⟩ := error_source6_spec bytes laws s r hv hin long
    have po : pickOf inst s r = o.map addr := pickOf_eq inst s r o ho
    refine ⟨o, ho, po, ?_, ?_, ?_⟩
    · intro a e; subst e; obtain ⟨x, rfl, -⟩ := hc; rfl
    · intro a e
      rw [po] at e
      cases o with
      | none => simp at e
      | some b => obtain ⟨x, rfl, valid⟩ := hc; simp [addr] at e; rw [← e]; exact valid
    · intro e
      rw [po] at e
      cases o with
      | none => exact hc
      | some b => simp at e

/-- The charge of the message `ErrorAction.send` queues for a report from a
source of its family: `1 +` the two addresses and the quote. -/
theorem errorOut_charge (q : List UInt8 → List UInt8) (ttl hop : Nat) (r : IpSpec.Report)
    (a : List UInt8) (la : a.length = if r.ipv6 then 16 else 4)
    (long : (if r.ipv6 then 40 else 16) ≤ r.invoking.length) :
    (IpSpec.errorOut q ttl hop r a).storage =
      2 * (if r.ipv6 then 16 else 4) +
        (if r.ipv6 then (r.invoking.take 1232).length else (q r.invoking).length) := by
  unfold IpSpec.errorOut IpSpec.IcmpOutgoing.storage
  rw [IpSpec.errorMessage_storage]
  cases hv : r.ipv6 <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at la long ⊢ <;>
    simp only [IpSpec.source4, IpSpec.source6, FictionetSpec.Ip.slice, List.length_take,
      List.length_drop, List.length_nil] <;> omega

/-- `error_goes` of a report raised under `Rel` whose invoking packet holds
its fixed header, with credit `credit`: the report goes exactly when
`IpSpec.goes` says, with the engine's pick, and then its octets are the
charge of the message it queues. -/
theorem error_goes_raised {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (hin : HeldIn bytes r.invoking)
    (long : (if r.ipv6 then 40 else 16) ≤ (held bytes r.invoking).length)
    (credit : U64) (quote : engine.Quote) :
    ∃ g, engine.Ip.error_goes inst s r credit quote = ok g ∧
      g.map (fun n => n.val) =
        (IpSpec.goes (conf s.config Q S F H) credit.val (reportView bytes r) (pickOf inst s r)).map
          (fun a => 1 + (IpSpec.errorOut (quoteRule quote) s.ttl.val s.hop_limit.val
            (reportView bytes r) a).storage) := by
  obtain ⟨o, ho, po, fam, valid, none_⟩ := pick_spec bytes laws s m rel r hin long
  have rv : (reportView bytes r).ipv6 = r.ipv6 := rfl
  have rinv : (reportView bytes r).invoking = held bytes r.invoking := rfl
  cases hv : r.ipv6 with
  | false =>
    have goesEq : IpSpec.goes (conf s.config Q S F H) credit.val (reportView bytes r)
        (pickOf inst s r) = pickOf inst s r := by
      unfold IpSpec.goes; simp [rv, hv]
    rw [goesEq, po]
    obtain ⟨q, hq, hqv⟩ := quote_length4_spec bytes laws r hv hin quote
    unfold engine.Ip.error_goes
    simp only [hv, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
    cases o with
    | none => exact ⟨none, rfl, rfl⟩
    | some a =>
      have a4 : isV6 a = false := by rw [fam a rfl, hv]
      obtain ⟨n, hn, hnv⟩ := octets_addr a
      have la : (addr a).length = 4 := by rw [length_addr, a4]; rfl
      obtain ⟨i1, h1, v1⟩ := ok_of_spec (U64.mul_spec (x := 2#u64) (y := n) (by scalar_tac))
      obtain ⟨i2, h2, v2⟩ := add_ok 1#u64 i1 (by simp at v1 ⊢; omega)
      have qsmall := quoteFor4_length_le (held bytes r.invoking) quote
      obtain ⟨i4, h4, v4⟩ := add_ok i2 q (by simp at v1 v2 ⊢; omega)
      refine ⟨some i4, by simp [hn, h1, h2, hq, h4], ?_⟩
      simp only [hv] at long
      simp only [Option.map_some, Option.some.injEq]
      rw [errorOut_charge _ _ _ _ _ (by rw [la, rv, hv]; rfl)
        (by rw [rv, rinv, hv]; exact long)]
      simp only [rv, hv, Bool.false_eq_true, ↓reduceIte, rinv, quoteRule]
      simp at v1 v2
      omega
  | true =>
    simp only [hv, ↓reduceIte] at long
    obtain ⟨g, hg, gnone, gsome⟩ := error_goes6_spec bytes laws s r hv hin long credit quote
    refine ⟨g, hg, ?_⟩
    unfold IpSpec.goes
    by_cases off : (reportView bytes r).ipv6 = true ∧
        (((reportView bytes r).kind = 1 ∧ (conf s.config Q S F H).unreachable6 = false) ∨
          credit.val < 1000)
    · have : g = none := gnone.mpr (by
        rcases off.2 with ⟨k, u⟩ | low
        · exact .inl ⟨k, u⟩
        · exact .inr (.inl low))
      simp [off, this]
    · simp only [off, ↓reduceIte]
      have on : ¬ ((r.kind.val = 1 ∧ s.config.unreachable6 = false) ∨ credit.val < 1000) := by
        intro h; exact off ⟨by rw [rv, hv], h⟩
      cases hp : pickOf inst s r with
      | none =>
        have : g = none := gnone.mpr (.inr (.inr (none_ hp)))
        simp [this]
      | some a =>
        cases g with
        | none =>
          rcases gnone.mp rfl with h | h | h
          · exact absurd (.inl h) on
          · exact absurd (.inr h) on
          · exact absurd (valid a hp) (h a)
        | some n =>
          have nv := gsome n rfl
          rw [po] at hp
          cases o with
          | none => simp at hp
          | some b =>
            simp only [Option.map_some, Option.some.injEq] at hp
            have la : a.length = 16 := by rw [← hp, length_addr, fam b rfl, hv]; rfl
            simp only [Option.map_some, Option.some.injEq]
            rw [errorOut_charge _ _ _ _ _ (by rw [la, rv, hv]; rfl) (by rw [rv, rinv, hv]; exact long)]
            simp only [rv, hv, ↓reduceIte, rinv, List.length_take]
            omega

/-- A reassembly is due exactly when its view is (`IpSpec.due`). -/
theorem due_slot (cfg : IpSpec.Config) (now : Nat) (r : engine.Reassembly B)
    (gs : List (engine.Fragment B)) :
    IpSpec.due cfg now (slot bytes r gs) =
      decide (r.first.val + IpSpec.timeout cfg (key r.key) ≤ now) := rfl

/-- The reports of `duePicks` are `Machine.tick`'s `errors`: the reports of
the due reassemblies, in order. -/
theorem duePicks_fst {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (now : Nat) :
    ∀ (xs : List (engine.Reassembly B)) (ys : List (IpSpec.Key × IpSpec.Reassembly)),
      List.Forall₂ (fun r e => ∃ gs, e = slot bytes r gs) xs ys →
      (duePicks bytes inst s now xs).map Prod.fst =
        (ys.filter (IpSpec.due (conf s.config Q S F H) now)).filterMap IpSpec.expiryReport
  | [], [], .nil => rfl
  | r :: xs, e :: ys, .cons ⟨gs, he⟩ rest => by
    subst he
    obtain ⟨o, ho, hov, -⟩ := expiry_report_spec bytes laws r gs
    have ih := duePicks_fst laws s now xs ys rest
    simp only [duePicks, List.map_append, slotPicks_eq bytes inst s now r o ho, ih,
      List.filter_cons, due_slot]
    by_cases d : r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key) ≤ now
    · simp only [d, ↓reduceIte, decide_true, List.filterMap_cons, ← hov]
      cases o <;> simp
    · simp [d]

/-- The picks of `duePicks` are the spec's (`IpSpec.Picked`), for
reassemblies held in their buffers whose offset-zero fragment holds its
fixed header. -/
theorem duePicks_picked {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : Nat) :
    ∀ (xs : List (engine.Reassembly B)), (∀ r ∈ xs, ReassemblyIn bytes r) →
      (∀ r ∈ xs, ∀ z, r.zero = some z →
        (if keyV6 r.key then 40 else 20) ≤ (held bytes z.invoking).length) →
      IpSpec.Picked (conf s.config Q S F H) (duePicks bytes inst s now xs)
  | [], _, _ => fun x hx => by simp [duePicks] at hx
  | r :: xs, rin, zh => by
    intro x hx
    simp only [duePicks, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨o, ho, -, fam⟩ := expiry_report_spec bytes laws r []
      rw [slotPicks_eq bytes inst s now r o ho] at hx
      split at hx
      · cases o with
        | none => simp at hx
        | some rep =>
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
          subst hx
          obtain ⟨v6, z, hz, heq, hheld⟩ := fam rep rfl
          have hin : HeldIn bytes rep.invoking := hheld (rin r (by simp) z hz).2
          have long : (if rep.ipv6 then 40 else 16) ≤ (held bytes rep.invoking).length := by
            have := zh r (by simp) z hz
            rw [heq, v6]
            cases hk : keyV6 r.key <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
          obtain ⟨-, -, -, -, valid, none_⟩ := pick_spec bytes laws s m rel rep hin long
          exact ⟨valid, none_⟩
      · simp at hx
    · exact duePicks_picked laws s m rel now xs (fun r' h => rin r' (by simp [h]))
        (fun r' h => zh r' (by simp [h])) x hx

theorem storageList_cons' {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    IpSpec.storageList f (x :: xs) = 1 + f x + IpSpec.storageList f xs := by
  simp only [IpSpec.storageList, Admission.charge_cons]

/-- A held reassembly as `Rel.slots` and `Rel.zeroHeaders` give it: its view
is `e`, its count of held octets is its fragments', it lies in its buffers,
and its offset-zero fragment holds its fixed header. -/
def SlotOk (r : engine.Reassembly B) (e : IpSpec.Key × IpSpec.Reassembly) : Prop :=
  ∃ gs, e = slot bytes r gs ∧
    r.held.val = IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)) ∧
    ReassemblyIn bytes r ∧ IpSpec.ZeroHasHeader e

/-- The engine's zero-header bound, from the spec's. -/
theorem SlotOk.zero {r : engine.Reassembly B} {e : IpSpec.Key × IpSpec.Reassembly}
    (h : SlotOk bytes r e) (z : engine.Zero B) (hz : r.zero = some z) :
    (if keyV6 r.key then 40 else 20) ≤ (held bytes z.invoking).length := by
  obtain ⟨gs, rfl, -, -, zh⟩ := h
  have := zh (IpRust.zero bytes z) (by simp [slot, hz])
  cases hk : r.key <;> simpa [IpSpec.headerOf, slot, key, IpRust.zero, keyV6, hk] using this

/-- `Links::next` on a row of the table. -/
theorem links_next_spec {T : Type} {N : Usize} (l : types.Links T N) (row : Usize)
    (h : row.val < N.val) : ∃ x, types.Links.impl.next l row = ok x ∧ x.val = nextOf l row.val := by
  unfold types.Links.impl.next
  have notN : ¬ row ≥ N := fun g => by have := (UScalar.le_equiv _ _).mp g; omega
  obtain ⟨x, hx, e⟩ := index_ok l.next row (by have := l.next.property; omega)
  exact ⟨x, by simp [notN, hx], by unfold nextOf; rw [getD_of_get e]⟩

/-- The engine state rebuilt from its own fields is the state. -/
theorem ip_eta {Q S F H : Usize} (s : engine.Ip B Q S F H) :
    ({ now := s.now, storage := s.storage, ttl := s.ttl, hop_limit := s.hop_limit, ids := s.ids,
       error_credit := s.error_credit, error_send_credit := s.error_send_credit,
       received := s.received, outputs := s.outputs, transmitted := s.transmitted, icmp := s.icmp,
       delivered := s.delivered, delivered_chain := s.delivered_chain, serials := s.serials,
       charges := s.charges, next_serial := s.next_serial, handed := s.handed, parked := s.parked,
       slots := s.slots,
       slot_chain := { head := s.slot_chain.head, tail := s.slot_chain.tail, len := s.slot_chain.len },
       fragments := s.fragments, recent := s.recent, id_stamps := s.id_stamps, sent := s.sent, paths := s.paths,
       routes := s.routes, failed := s.failed, config := s.config } : engine.Ip B Q S F H) = s := rfl

/-- The charge of a list of reassemblies as `Machine.storage` counts them. -/
abbrev slotCharges (ys : List (IpSpec.Key × IpSpec.Reassembly)) : Nat :=
  IpSpec.storageList (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage) ys

/-- `due_reports`' loop from chain position `k` on, with the running counts
`reports`, `added`, `freed` and credit `credit`: it adds the count and the
charges of the messages `IpSpec.raised` queues for the due reports from `k`
on (with the engine's picks and `quote`'s rule), and the charges of the due
reassemblies from `k` on. -/
theorem due_reports_loop_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (xs : List (engine.Reassembly B)) (holds : ChainHolds s.slots s.slot_chain xs)
    (ok_ : List.Forall₂ (SlotOk bytes) xs m.slots) (now : U64) (quote : engine.Quote) :
    ∀ j (k : Usize) (row reports : Usize) (added freed credit : U64),
      k.val + j = xs.length →
      (k.val < xs.length → (rowsOf s.slots s.slot_chain)[k.val]? = some row.val) →
      reports.val + j ≤ xs.length →
      added.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
          (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
            credit.val (duePicks bytes inst s now.val (xs.drop k.val))).1 < 2 ^ 64 →
      freed.val + slotCharges ((m.slots.drop k.val).filter (IpSpec.due (conf s.config Q S F H) now.val))
        < 2 ^ 64 →
      ∃ res : Usize × U64 × U64,
        engine.Ip.due_reports_loop inst s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain.head s.slot_chain.tail s.slot_chain.len
          s.fragments s.recent s.id_stamps s.sent s.paths s.routes s.failed s.config now quote reports added
          freed credit row k = ok res ∧
        res.1.val = reports.val + (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val
          s.hop_limit.val credit.val (duePicks bytes inst s now.val (xs.drop k.val))).1.length ∧
        res.2.1.val = added.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
          (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
            credit.val (duePicks bytes inst s now.val (xs.drop k.val))).1 ∧
        res.2.2.val = freed.val +
          slotCharges ((m.slots.drop k.val).filter (IpSpec.due (conf s.config Q S F H) now.val))
  | 0, k, row, reports, added, freed, credit, hk, _, _, _, _ => by
    rw [engine.Ip.due_reports_loop]
    have len : s.slot_chain.len.val = xs.length := holds.length
    have nk : ¬ k < s.slot_chain.len := fun h => by
      have := (UScalar.lt_equiv _ _).mp h; omega
    have dx : xs.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    have dy : m.slots.drop k.val = [] :=
      List.drop_eq_nil_of_le (by rw [← ok_.length_eq]; omega)
    refine ⟨(reports, added, freed), by simp [nk], ?_, ?_, ?_⟩ <;>
      simp [dx, dy, duePicks, IpSpec.raised, IpSpec.storageList]
  | j + 1, k, row, reports, added, freed, credit, hk, hrow, hrep, hadd, hfreed => by
    have len : s.slot_chain.len.val = xs.length := holds.length
    have kx : k.val < xs.length := by omega
    have ky : k.val < m.slots.length := by rw [← ok_.length_eq]; exact kx
    have hr := hrow kx
    -- The reassembly at `k`, its view and its row.
    have dx : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons kx
    have dy : m.slots.drop k.val = m.slots[k.val] :: m.slots.drop (k.val + 1) :=
      List.drop_eq_getElem_cons ky
    have sok : SlotOk bytes xs[k.val] m.slots[k.val] := ok_.get kx ky
    obtain ⟨gs, he, held_, rin, zh⟩ := sok
    obtain ⟨r', hr', hitem⟩ := holds.items k.val kx
    rw [hr] at hr'
    cases hr'
    have rowS : row.val < S.val := by
      have := rel.slots.1.below row.val (by simp [List.mem_of_getElem? hr])
      have := rel.slots.1.fresh; omega
    -- Its charge fits in 64 bits (it is part of the storage).
    have small : 1 + (slot bytes xs[k.val] gs).1.storage + (slot bytes xs[k.val] gs).2.storage < 2 ^ 64 := by
      have h1 : slotCharges (m.slots.drop k.val) ≤ slotCharges m.slots := Admission.charge_drop_le _ _ _
      have h2 : slotCharges m.slots ≤ m.storage := by unfold slotCharges IpSpec.Machine.storage; omega
      have h3 := rel.storage
      have h4 : s.storage.val < 2 ^ 64 := by scalar_tac
      rw [dy, he] at h1
      simp only [slotCharges, IpSpec.storageList, Admission.charge_cons] at h1 h2
      omega
    -- Every report it makes is held and holds its header, so `error_goes` returns.
    have repOk : ∀ rep, engine.expiry_report inst.corecloneCloneInst xs[k.val] = ok (some rep) →
        HeldIn bytes rep.invoking ∧ (if rep.ipv6 then 40 else 16) ≤ (held bytes rep.invoking).length ∧
        rep.ipv6 = keyV6 xs[k.val].key := by
      intro rep hrep'
      obtain ⟨o, ho, -, fam⟩ := expiry_report_spec bytes laws xs[k.val] gs
      rw [hrep'] at ho
      cases Result.ok_injective ho
      obtain ⟨v6, z, hz, heq, hheld⟩ := fam rep rfl
      refine ⟨hheld (rin z hz).2, ?_, v6⟩
      have := SlotOk.zero bytes ⟨gs, he, held_, rin, zh⟩ z hz
      rw [heq, v6]
      cases hk : keyV6 xs[k.val].key <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
        omega
    have goesOk : ∀ rep, engine.expiry_report inst.corecloneCloneInst xs[k.val] = ok (some rep) →
        ∃ goes, engine.Ip.error_goes inst s rep credit quote = ok goes := by
      intro rep h
      obtain ⟨hin, long, -⟩ := repOk rep h
      obtain ⟨g, hg, -⟩ := error_goes_raised bytes laws s m rel rep hin long credit quote
      exact ⟨g, hg⟩
    obtain ⟨ex, hex, exDue, notDue, isDue⟩ :=
      expiry_spec bytes laws s xs[k.val] gs rin held_ small now credit quote goesOk
    have exAt : engine.Ip.expiry_at inst s row now credit quote = ok ex := by
      unfold engine.Ip.expiry_at
      rw [links_get_some s.slots row rowS xs[k.val] hitem, bind_ok]
      exact hex
    -- The next row.
    obtain ⟨nx, hnx, hnxv⟩ := links_next_spec s.slots row rowS
    have hrow' : k.val + 1 < xs.length → (rowsOf s.slots s.slot_chain)[k.val + 1]? = some nx.val := by
      intro h; rw [hnxv]; exact chain_succ s.slots s.slot_chain k.val (by omega) row.val hr
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have k1v : k1.val = k.val + 1 := by simpa using hk1v
    have lt : k < s.slot_chain.len := (UScalar.lt_equiv _ _).mpr (by omega)
    rw [engine.Ip.due_reports_loop]
    simp only [lt, ↓reduceIte, exAt, bind_ok]
    -- The report of `xs[k]`, if it is due, and what `raised` makes of it.
    obtain ⟨o, ho, hov, -⟩ := expiry_report_spec bytes laws xs[k.val] gs
    have picks : duePicks bytes inst s now.val (xs.drop k.val) =
        slotPicks bytes inst s now.val xs[k.val] ++ duePicks bytes inst s now.val (xs.drop k1.val) := by
      rw [dx, k1v]; rfl
    have sp := slotPicks_eq bytes inst s now.val xs[k.val] o ho
    rw [picks] at hadd ⊢
    rw [dy] at hfreed
    rw [dy]
    by_cases d : xs[k.val].first.val + IpSpec.timeout (conf s.config Q S F H) (key xs[k.val].key) ≤ now.val
    · -- Due: its charge is freed, and its report goes as `error_goes` says.
      have dd : ex.due = true := by rw [exDue, due_slot]; simp [d]
      have dspec : IpSpec.due (conf s.config Q S F H) now.val m.slots[k.val] = true := by
        rw [he, due_slot]; simp [d]
      obtain ⟨size, ipv, o', ho', -, onone, osome⟩ := isDue dd
      rw [ho] at ho'
      cases Result.ok_injective ho'
      simp only [List.filter_cons, dspec, ↓reduceIte] at hfreed ⊢
      have fs : slotCharges (m.slots[k.val] :: (m.slots.drop (k.val + 1)).filter
          (IpSpec.due (conf s.config Q S F H) now.val)) = ex.size.val +
          slotCharges ((m.slots.drop (k.val + 1)).filter (IpSpec.due (conf s.config Q S F H) now.val)) := by
        simp only [slotCharges, IpSpec.storageList, Admission.charge_cons, size, he]
        omega
      rw [fs] at hfreed ⊢
      obtain ⟨f1, hf1, hf1v⟩ := add_ok freed ex.size (by omega)
      simp only [dd, ↓reduceIte, hf1, bind_ok]
      cases o with
      | none =>
        obtain ⟨g0, oc⟩ := onone rfl
        rw [sp] at hadd ⊢
        simp only [d, ↓reduceIte, Option.map_none, Option.toList_none, List.nil_append] at hadd ⊢
        simp only [g0, Bool.false_eq_true, ↓reduceIte, hnx, hk1, bind_ok]
        obtain ⟨res, run, r1, r2, r3⟩ := due_reports_loop_spec laws s m rel xs holds ok_ now quote
          j k1 nx reports added f1 credit (by omega) (by rw [k1v]; exact hrow') (by omega)
          hadd (by rw [k1v]; omega)
        refine ⟨res, by simp [run], r1, r2, ?_⟩
        rw [r3, hf1v, k1v]; omega
      | some rep =>
        obtain ⟨g, hg, gs1, go1⟩ := osome rep rfl
        obtain ⟨hin, long, v6⟩ := repOk rep ho
        obtain ⟨g', hg', gv⟩ := error_goes_raised bytes laws s m rel rep hin long credit quote
        rw [hg] at hg'
        cases Result.ok_injective hg'
        rw [sp] at hadd ⊢
        simp only [d, ↓reduceIte, Option.map_some, Option.toList_some, List.singleton_append]
          at hadd ⊢
        cases hgo : IpSpec.goes (conf s.config Q S F H) credit.val (reportView bytes rep)
            (pickOf inst s rep) with
        | none =>
          rw [hgo] at gv
          have gn : g = none := by cases g <;> simp_all
          subst gn
          have rs : IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
              credit.val ((reportView bytes rep, pickOf inst s rep) ::
                duePicks bytes inst s now.val (xs.drop k1.val)) =
              IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
                credit.val (duePicks bytes inst s now.val (xs.drop k1.val)) := by
            simp only [IpSpec.raised, hgo]
          rw [rs] at hadd ⊢
          simp only [gs1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hnx, hk1, bind_ok]
          obtain ⟨res, run, r1, r2, r3⟩ := due_reports_loop_spec laws s m rel xs holds ok_ now quote
            j k1 nx reports added f1 credit (by omega) (by rw [k1v]; exact hrow') (by omega)
            hadd (by rw [k1v]; omega)
          refine ⟨res, by simp [run], by rw [r1, k1v], by rw [r2, k1v], ?_⟩
          rw [r3, hf1v, k1v]; omega
        | some a =>
          rw [hgo] at gv
          obtain ⟨n, rfl⟩ : ∃ n, g = some n := by cases g <;> simp_all
          simp only [Option.map_some, Option.some.injEq] at gv
          have rs : IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
              credit.val ((reportView bytes rep, pickOf inst s rep) ::
                duePicks bytes inst s now.val (xs.drop k1.val)) =
              (IpSpec.errorOut (quoteRule quote) s.ttl.val s.hop_limit.val (reportView bytes rep) a ::
                (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
                  (IpSpec.spend credit.val (reportView bytes rep))
                  (duePicks bytes inst s now.val (xs.drop k1.val))).1,
                (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
                  (IpSpec.spend credit.val (reportView bytes rep))
                  (duePicks bytes inst s now.val (xs.drop k1.val))).2) := by
            simp only [IpSpec.raised, hgo]
          rw [rs] at hadd ⊢
          simp only [storageList_cons'] at hadd ⊢
          -- The credit after it: 1000 less for an IPv6 report, which goes only with 1000.
          have enough : rep.ipv6 = true → 1000 ≤ credit.val := by
            intro h6
            unfold IpSpec.goes at hgo
            by_contra low
            have : (reportView bytes rep).ipv6 = true ∧
                (((reportView bytes rep).kind = 1 ∧ (conf s.config Q S F H).unreachable6 = false) ∨
                  credit.val < 1000) := ⟨h6, .inr (by omega)⟩
            simp [this] at hgo
          have ipv : ex.ipv6 = rep.ipv6 := by rw [ipv, v6]
          obtain ⟨c1, hc1, hc1v⟩ : ∃ c1 : U64, (if ex.ipv6 then credit - 1000#u64 else ok credit) = ok c1 ∧
              c1.val = IpSpec.spend credit.val (reportView bytes rep) := by
            unfold IpSpec.spend
            cases h6 : rep.ipv6
            · exact ⟨credit, by simp [ipv, h6], by simp [reportView, h6]⟩
            · obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (U64.sub_spec (x := credit) (y := 1000#u64)
                (by have := enough h6; simpa using this))
              exact ⟨c1, by simp [ipv, h6, hc1], by simp [reportView, h6]; simpa using hc1v.1⟩
          obtain ⟨rp1, hrp1, hrp1v⟩ := ok_of_spec (Usize.add_spec (x := reports) (y := 1#usize)
            (by scalar_tac))
          obtain ⟨a1, ha1, ha1v⟩ := add_ok added n (by omega)
          simp only [gs1, Option.isSome_some, ↓reduceIte, hrp1, ha1, hc1, Option.getD_some, go1,
            hnx, hk1, bind_ok]
          obtain ⟨res, run, r1, r2, r3⟩ := due_reports_loop_spec laws s m rel xs holds ok_ now quote
            j k1 nx rp1 a1 f1 c1 (by omega) (by rw [k1v]; exact hrow') (by simp at hrp1v; omega)
            (by rw [hc1v, ha1v, gv]; omega) (by rw [k1v]; omega)
          refine ⟨res, by simp [run], ?_, ?_, ?_⟩
          · rw [r1, hc1v, List.length_cons]; simp at hrp1v; omega
          · rw [r2, hc1v, ha1v, gv]; omega
          · rw [r3, hf1v, k1v]; omega
    · -- Not due: nothing changes.
      have dd : ex.due = false := by rw [exDue, due_slot]; simp [d]
      have dspec : IpSpec.due (conf s.config Q S F H) now.val m.slots[k.val] = false := by
        rw [he, due_slot]; simp [d]
      rw [notDue dd]
      rw [sp] at hadd ⊢
      simp only [d, ↓reduceIte, List.nil_append, List.filter_cons, dspec, Bool.false_eq_true]
        at hadd hfreed ⊢
      simp only [engine.NO_EXPIRY, Bool.false_eq_true, ↓reduceIte, hnx, hk1, bind_ok]
      obtain ⟨res, run, r1, r2, r3⟩ := due_reports_loop_spec laws s m rel xs holds ok_ now quote
        j k1 nx reports added freed credit (by omega) (by rw [k1v]; exact hrow') (by omega)
        hadd (by rw [k1v]; exact hfreed)
      exact ⟨res, run, by rw [r1, k1v], by rw [r2, k1v], by rw [r3, k1v]⟩


theorem forall2_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ a ∈ l1, ∃ b ∈ l2, R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, r⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

/-- A report's message is no larger than the reassembly it replaces: two
addresses of the key's family and a quote of the kept datagram. -/
theorem errorOut_le_slot (q : List UInt8 → List UInt8) (hq : ∀ d, (q d).length ≤ d.length)
    (ttl hop : Nat) (r : engine.Reassembly B) (gs : List (engine.Fragment B)) (rep : engine.Report B)
    (a : List UInt8) (la : a.length = if rep.ipv6 then 16 else 4) (v6 : rep.ipv6 = keyV6 r.key)
    (z : engine.Zero B) (hz : r.zero = some z) (heq : held bytes rep.invoking = held bytes z.invoking) :
    (IpSpec.errorOut q ttl hop (reportView bytes rep) a).storage ≤
      (slot bytes r gs).1.storage + (slot bytes r gs).2.storage := by
  have hk : (key r.key).storage = if keyV6 r.key then 32 else 8 := by
    cases r.key <;> simp [key, IpSpec.Key.storage, a4, a16, natBytes_length, keyV6]
  have z2 : (slot bytes r gs).2.storage ≥ (held bytes z.invoking).length := by
    simp only [slot, IpSpec.Reassembly.storage, hz, Option.map_some, IpRust.zero]
    omega
  have hq' := hq (held bytes rep.invoking)
  simp only [IpSpec.errorOut, IpSpec.IcmpOutgoing.storage, IpSpec.errorMessage_storage, reportView,
    List.length_nil] at la ⊢
  have s1 : (slot bytes r gs).1.storage = (key r.key).storage := rfl
  rw [s1, hk, ← v6]
  rw [heq] at hq'
  by_cases h6 : rep.ipv6 = true
  · simp only [h6, ↓reduceIte] at la ⊢
    simp only [IpSpec.source6, FictionetSpec.Ip.slice, List.length_take, List.length_drop, heq]
    omega
  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at la ⊢
    simp only [IpSpec.source4, FictionetSpec.Ip.slice, List.length_take, List.length_drop, heq]
    omega

/-- The messages a tick's reports queue take no more than the due
reassemblies held, whatever the credit. -/
theorem raised_le_slots {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (now : Nat) (q : List UInt8 → List UInt8)
    (hq : ∀ d, (q d).length ≤ d.length) (ttl hop : Nat) :
    ∀ (xs : List (engine.Reassembly B)) (ys : List (IpSpec.Key × IpSpec.Reassembly)) (c : Nat),
      List.Forall₂ (SlotOk bytes) xs ys →
      IpSpec.Picked (conf s.config Q S F H) (duePicks bytes inst s now xs) →
      IpSpec.storageList IpSpec.IcmpOutgoing.storage
          (IpSpec.raised (conf s.config Q S F H) q ttl hop c (duePicks bytes inst s now xs)).1 ≤
        slotCharges (ys.filter (IpSpec.due (conf s.config Q S F H) now))
  | [], [], c, .nil, _ => by simp [duePicks, IpSpec.raised, IpSpec.storageList]
  | r :: xs, e :: ys, c, .cons sok rest, pick => by
    obtain ⟨gs, he, -, -, -⟩ := sok
    obtain ⟨o, ho, -, fam⟩ := expiry_report_spec bytes laws r gs
    have sp := slotPicks_eq bytes inst s now r o ho
    have pickRest : IpSpec.Picked (conf s.config Q S F H) (duePicks bytes inst s now xs) :=
      fun x hx => pick x (by simp only [duePicks, List.mem_append]; exact .inr hx)
    simp only [duePicks, sp, List.filter_cons, he, due_slot] at pick ⊢
    by_cases d : r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key) ≤ now
    · simp only [d, ↓reduceIte, decide_true] at pick ⊢
      have tail : ∀ c', IpSpec.storageList IpSpec.IcmpOutgoing.storage
          (IpSpec.raised (conf s.config Q S F H) q ttl hop c' (duePicks bytes inst s now xs)).1 ≤
          slotCharges ((slot bytes r gs) :: ys.filter (IpSpec.due (conf s.config Q S F H) now)) := by
        intro c'
        have := raised_le_slots laws s now q hq ttl hop xs ys c' rest pickRest
        simp only [slotCharges, storageList_cons'] at this ⊢
        omega
      cases o with
      | none => simpa using tail c
      | some rep =>
        simp only [Option.map_some, Option.toList_some, List.singleton_append] at pick ⊢
        unfold IpSpec.raised
        cases hg : IpSpec.goes (conf s.config Q S F H) c (reportView bytes rep) (pickOf inst s rep) with
        | none => exact tail c
        | some a =>
          simp only [storageList_cons', slotCharges]
          have t := raised_le_slots laws s now q hq ttl hop xs ys (IpSpec.spend c (reportView bytes rep))
            rest pickRest
          simp only [slotCharges] at t
          obtain ⟨v6, z, hz, heq, -⟩ := fam rep rfl
          have pa : pickOf inst s rep = some a := by
            unfold IpSpec.goes at hg; split at hg
            · cases hg
            · exact hg
          have valid := (pick _ (List.mem_cons_self ..)).1 a pa
          have la := IpSpec.errorSource_length valid
          have le := errorOut_le_slot bytes q hq ttl hop r gs rep a (by rw [la]; rfl)
            v6 z hz heq
          omega
    · simp only [d, ↓reduceIte, List.nil_append, decide_false, Bool.false_eq_true] at pick ⊢
      exact raised_le_slots laws s now q hq ttl hop xs ys c rest pick

/-- `due_reports` under `Rel`, at a clock no earlier than the engine's: the
count and charge of the messages the due reports queue (`IpSpec.raised`,
from the refilled credit of `Machine.tick`, with the engine's picks and
`quote`'s rule), and the charge of the due reassemblies. -/
theorem due_reports_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (xs : List (engine.Reassembly B)) (holds : ChainHolds s.slots s.slot_chain xs)
    (ok_ : List.Forall₂ (SlotOk bytes) xs m.slots) (now : U64) (later : s.now.val ≤ now.val)
    (quote : engine.Quote) :
    ∃ d, engine.Ip.due_reports inst s now quote = ok d ∧
      d.reports.val = (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val
        s.hop_limit.val (m.tick (conf s.config Q S F H) now.val).errorCredit
        (duePicks bytes inst s now.val xs)).1.length ∧
      d.added.val = IpSpec.storageList IpSpec.IcmpOutgoing.storage
        (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
          (m.tick (conf s.config Q S F H) now.val).errorCredit (duePicks bytes inst s now.val xs)).1 ∧
      d.freed.val = slotCharges (m.slots.filter (IpSpec.due (conf s.config Q S F H) now.val)) := by
  have pick := duePicks_picked bytes laws s m rel now.val xs
    (fun r hr => by
      obtain ⟨e, -, gs, -, -, rin, -⟩ := forall2_left ok_ r hr
      exact rin)
    (fun r hr z hz => by
      obtain ⟨e, -, hre⟩ := forall2_left ok_ r hr
      exact SlotOk.zero bytes hre z hz)
  obtain ⟨el, hel, helv⟩ := ok_of_spec (U64.sub_spec (x := now) (y := s.now) later)
  obtain ⟨c, hc, hcv⟩ := refill_spec inst s s.error_credit el (rel.valid.errorRate)
  have cv : c.val = (m.tick (conf s.config Q S F H) now.val).errorCredit := by
    rw [hcv, IpSpec.Machine.tick_eq]
    simp only [conf, rel.errorCredit, rel.now, helv.1]
  have freedLe : slotCharges (m.slots.filter (IpSpec.due (conf s.config Q S F H) now.val)) ≤
      m.storage := by
    have := IpSpec.storageList_filter (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage)
      (IpSpec.due (conf s.config Q S F H) now.val) m.slots
    unfold slotCharges IpSpec.Machine.storage; omega
  have addLe := raised_le_slots bytes laws s now.val (quoteRule quote)
    (fun d => (quoteFor4_quoted d quote).1.length_le) s.ttl.val s.hop_limit.val xs m.slots c.val ok_ pick
  have st : m.storage < 2 ^ 64 := by rw [rel.storage]; scalar_tac
  obtain ⟨⟨rr, ra, rf⟩, run, r1, r2, r3⟩ := due_reports_loop_spec bytes laws s m rel xs holds ok_ now quote
    xs.length 0#usize s.slot_chain.head 0#usize 0#u64 0#u64 c (by simp)
    (fun h => by rw [← rowsOf_head s.slots s.slot_chain (by rw [holds.length]; simpa using h)]; rfl)
    (by simp) (by simp; omega) (by simp; omega)
  refine ⟨{ reports := rr, added := ra, freed := rf }, ?_, ?_, ?_, ?_⟩
  · unfold engine.Ip.due_reports
    simp only [hel, hc, bind_ok]
    simp [run]
  · simp only at r1 ⊢; rw [r1, ← cv]; simp
  · simp only at r2 ⊢; rw [r2, ← cv]; simp
  · simp only at r3 ⊢; rw [r3]; simp

end DueReports

end IpRust

#print axioms IpRust.pick_spec
#print axioms IpRust.error_goes_raised
#print axioms IpRust.duePicks_fst
#print axioms IpRust.duePicks_picked
#print axioms IpRust.due_reports_loop_spec
#print axioms IpRust.raised_le_slots
#print axioms IpRust.due_reports_spec
