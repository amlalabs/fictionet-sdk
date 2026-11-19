import IpRustDueReports
import IpRustFreeSlot
import IpRustTickHistories

/-! # The tick's slot loop: removing the due reassemblies

`expire_slots` walks the slot chain once. Each due reassembly is freed
(`free_slot_spec`) and, when the tick sends (`Reports::Send`), its Time
Exceeded report is raised at once (`error_action`, through
`error_action4_run` or `error_action6_run`, or no message when
`IpSpec.goes` says none). `Machine.tick` instead removes every due
reassembly first and drains `errors` after; the two meet in
`IpSpec.raiseAll` (`IpTickLeast.lean`).

* `ExpireAt`: the engine after the first `k` chain positions, against the
  partly expired spec state: the slot chain holds the reassemblies kept so
  far and the ones not yet looked at, the fragments table holds their
  chains, the ICMP queue holds the old messages and those raised so far
  (`IpSpec.raised` over the reports of the first `k` positions), the error
  credit is the fold's, and the storage is the old storage less the freed
  reassemblies plus the raised messages.
* `expire_slots_loop_spec`: the loop keeps `ExpireAt` from `k` to the end. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section ExpireSlots

variable {B : Type} (bytes : B → List U8)

/-- A reassembly is due at `now` (`IpSpec.due` of its view, `due_slot`). -/
def dueE (cfg : IpSpec.Config) (now : Nat) (r : engine.Reassembly B) : Bool :=
  decide (r.first.val + IpSpec.timeout cfg (key r.key) ≤ now)

/-- A reassembly as `Rel.slots` holds it in the fragments table `f`. -/
def SlotIn {F : Usize} (f : types.Links (engine.Fragment B) F) (r : engine.Reassembly B)
    (e : IpSpec.Key × IpSpec.Reassembly) : Prop :=
  ∃ fs, ChainHolds f r.fragments fs ∧ Arranged bytes r fs e ∧ ∀ g ∈ fs, FragmentIn bytes g

/-- What the tick raises for the reports of `pre` (the first chain
positions): with `Send quote`, the fold with the engine's picks (read from
`s`, the state the tick decided on) and `quote`'s rule, from credit `c0`;
with `Silent`, nothing, and the credit stays. -/
noncomputable def raisedFor {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now c0 : Nat) (reports : engine.Reports)
    (pre : List (engine.Reassembly B)) : List IpSpec.IcmpOutgoing × Nat :=
  match reports with
  | .Send quote => IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val c0
      (duePicks bytes inst s now pre)
  | .Silent => ([], c0)

/-- Appending reassemblies appends their picked reports. -/
theorem duePicks_append {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now : Nat) (xs ys : List (engine.Reassembly B)) :
    duePicks bytes inst s now (xs ++ ys) =
      duePicks bytes inst s now xs ++ duePicks bytes inst s now ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, duePicks, ih, List.append_assoc]

/-- Raising an appended list continues from the first list's remaining credit. -/
theorem raised_append (cfg : IpSpec.Config) (q : List UInt8 → List UInt8) (ttl hop : Nat)
    (xs ys : List IpSpec.PickedReport) (c : Nat) :
    IpSpec.raised cfg q ttl hop c (xs ++ ys) =
      ((IpSpec.raised cfg q ttl hop c xs).1 ++
        (IpSpec.raised cfg q ttl hop (IpSpec.raised cfg q ttl hop c xs).2 ys).1,
       (IpSpec.raised cfg q ttl hop (IpSpec.raised cfg q ttl hop c xs).2 ys).2) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, IpSpec.raised]
    cases IpSpec.goes cfg c x.1 x.2 <;> simp only [ih, List.cons_append]

/-- An empty prefix raises nothing in either report mode. -/
theorem raisedFor_nil {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now c : Nat) (reports : engine.Reports) :
    raisedFor bytes inst s now c reports [] = ([], c) := by
  cases reports <;> rfl

/-- The tick's raised reports and remaining credit compose over prefixes. -/
theorem raisedFor_append {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now c : Nat) (reports : engine.Reports)
    (xs ys : List (engine.Reassembly B)) :
    raisedFor bytes inst s now c reports (xs ++ ys) =
      ((raisedFor bytes inst s now c reports xs).1 ++
        (raisedFor bytes inst s now (raisedFor bytes inst s now c reports xs).2 reports ys).1,
       (raisedFor bytes inst s now (raisedFor bytes inst s now c reports xs).2 reports ys).2) := by
  cases reports with
  | Silent => rfl
  | Send quote =>
    simp only [raisedFor, duePicks_append]
    exact raised_append (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
      (duePicks bytes inst s now xs) (duePicks bytes inst s now ys) c

/-- One error action realizes the singleton report fold, including suppression. -/
theorem error_action_raised {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (t : engine.Ip B Q S F H) (cfg : t.config = s.config)
    (ttl : t.ttl = s.ttl) (hop : t.hop_limit = s.hop_limit)
    (r : engine.Report B) (hin : HeldIn bytes r.invoking)
    (long : (if r.ipv6 then 40 else 16) ≤ (held bytes r.invoking).length)
    (quote : engine.Quote) (queue : List (engine.IcmpOutgoing B))
    (ring : DequeProofs.Holds t.icmp queue)
    (room : queue.length + (IpSpec.raised (conf s.config Q S F H) (quoteRule quote)
      s.ttl.val s.hop_limit.val t.error_credit.val [(reportView bytes r, pickOf inst s r)]).1.length ≤ Q.val)
    (budget : t.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
      (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
        t.error_credit.val [(reportView bytes r, pickOf inst s r)]).1 < 2 ^ 64) :
    ∃ q v c os, engine.Ip.error_action inst t r quote =
        ok { t with icmp := q, storage := v, error_credit := c } ∧
      DequeProofs.Holds q (queue ++ os) ∧
      os.map (outgoing bytes) = (IpSpec.raised (conf s.config Q S F H) (quoteRule quote)
        s.ttl.val s.hop_limit.val t.error_credit.val [(reportView bytes r, pickOf inst s r)]).1 ∧
      (∀ o ∈ os, OutgoingIn bytes o) ∧
      c.val = (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
        t.error_credit.val [(reportView bytes r, pickOf inst s r)]).2 ∧
      v.val = t.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
        (IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
          t.error_credit.val [(reportView bytes r, pickOf inst s r)]).1 := by
  obtain ⟨src, hs, hp, fam, -, -⟩ := pick_spec bytes laws s m rel r hin long
  have source : engine.Ip.error_source inst t r = ok src := by
    unfold engine.Ip.error_source
    rw [cfg]
    exact hs
  cases hv : r.ipv6 with
  | false =>
    have go : IpSpec.goes (conf s.config Q S F H) t.error_credit.val
        (reportView bytes r) (pickOf inst s r) = src.map addr := by
      simp [IpSpec.goes, reportView, hv, hp]
    rw [IpSpec.raised, go] at room budget ⊢
    have spend : IpSpec.spend t.error_credit.val (reportView bytes r) = t.error_credit.val := by
      simp [IpSpec.spend, reportView, hv]
    simp only [IpSpec.raised, spend] at room budget ⊢
    cases src with
    | none =>
      refine ⟨t.icmp, t.storage, t.error_credit, [], ?_, ?_, rfl, by simp, rfl, ?_⟩
      · simp [engine.Ip.error_action, hv, source]
      · simpa using ring
      · simp [IpSpec.storageList]
    | some a =>
      have av := fam a rfl
      rw [hv] at av
      cases a with
      | V6 a => cases av
      | V4 a =>
        simp only [Option.map_some, List.length_cons, List.length_nil,
          IpSpec.storageList, Admission.charge_cons, Admission.charge_nil, addr] at room budget ⊢
        have charge : (IpSpec.errorOut (quoteRule quote) s.ttl.val s.hop_limit.val
            (reportView bytes r) (a4 a)).storage =
            8 + (quoteFor4 (held bytes r.invoking) quote).length := by
          rw [errorOut_charge _ _ _ _ _ (by simp [reportView, hv, length_a4]) long]
          simp [reportView, hv, quoteRule]
        simp only [hv, Bool.false_eq_true, ↓reduceIte] at long
        rw [charge] at budget
        obtain ⟨o, q, v, run, qr, oi, ov, vv⟩ := error_action4_run bytes laws t r hv hin
          long quote a source queue ring (by omega) (by omega)
        refine ⟨q, v, t.error_credit, [o], run, qr, ?_, ?_, rfl, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          rw [ov, ttl]
          simp [IpSpec.errorOut, reportView, hv, quoteRule]
        · intro x hx; simpa using (List.mem_singleton.mp hx ▸ oi)
        · rw [charge]; omega
  | true =>
    have go : IpSpec.goes (conf s.config Q S F H) t.error_credit.val
        (reportView bytes r) (pickOf inst s r) =
        if (r.kind.val = 1 ∧ s.config.unreachable6 = false) ∨ t.error_credit.val < 1000
        then none else src.map addr := by
      change (if r.ipv6 = true ∧ ((r.kind.val = 1 ∧ s.config.unreachable6 = false) ∨
        t.error_credit.val < 1000) then none else pickOf inst s r) = _
      simp only [hv, true_and, hp]
    have offEq : (r.kind = 1#u8 ∧ t.config.unreachable6 = false) ↔
        (r.kind.val = 1 ∧ s.config.unreachable6 = false) := by
      rw [cfg, u_eq]; rfl
    by_cases off : r.kind.val = 1 ∧ s.config.unreachable6 = false
    · have off' := offEq.mpr off
      rw [IpSpec.raised, go]
      simp only [off, IpSpec.raised]
      refine ⟨t.icmp, t.storage, t.error_credit, [], ?_, ?_, rfl, by simp, rfl, ?_⟩
      · simp [engine.Ip.error_action, hv, off']
      · simpa using ring
      · simp [IpSpec.storageList]
    · have off' : ¬ (r.kind = 1#u8 ∧ t.config.unreachable6 = false) := by
        rwa [offEq]
      by_cases low : t.error_credit.val < 1000
      · have low' : t.error_credit < 1000#u64 := low
        rw [IpSpec.raised, go]
        simp only [low, or_true, ↓reduceIte, IpSpec.raised]
        refine ⟨t.icmp, t.storage, t.error_credit, [], ?_, ?_, rfl, by simp, rfl, ?_⟩
        · simp [engine.Ip.error_action, hv, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true, off', low']
        · simpa using ring
        · simp [IpSpec.storageList]
      · have low' : ¬ t.error_credit < 1000#u64 := low
        rw [IpSpec.raised, go] at room budget ⊢
        have spend : IpSpec.spend t.error_credit.val (reportView bytes r) =
            t.error_credit.val - 1000 := by simp [IpSpec.spend, reportView, hv]
        simp only [off, low, or_self, ↓reduceIte, IpSpec.raised, spend] at room budget ⊢
        cases src with
        | none =>
          refine ⟨t.icmp, t.storage, t.error_credit, [], ?_, ?_, rfl, by simp, rfl, ?_⟩
          · simp [engine.Ip.error_action, hv, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true, off', low', source]
          · simpa using ring
          · simp [IpSpec.storageList]
        | some a =>
          have av := fam a rfl
          rw [hv] at av
          cases a with
          | V4 a => cases av
          | V6 a =>
            simp only [Option.map_some, List.length_cons, List.length_nil,
              IpSpec.storageList, Admission.charge_cons, Admission.charge_nil, addr] at room budget ⊢
            have charge : (IpSpec.errorOut (quoteRule quote) s.ttl.val s.hop_limit.val
                (reportView bytes r) (a16 a)).storage =
                32 + min (held bytes r.invoking).length 1232 := by
              rw [errorOut_charge _ _ _ _ _ (by simp [reportView, hv, length_a16]) long]
              simp [reportView, hv, List.length_take, Nat.min_comm]
            simp only [hv, ↓reduceIte] at long
            rw [charge] at budget
            obtain ⟨o, q, v, c, run, qr, oi, ov, vv, cv⟩ := error_action6_run bytes laws t r hv
              hin long quote a source (by simpa only [cfg] using off) (by omega)
              queue ring (by omega) (by omega)
            refine ⟨q, v, c, [o], run, qr, ?_, ?_, cv, ?_⟩
            · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              rw [ov, hop]
              simp [IpSpec.errorOut, reportView, hv]
            · intro x hx; simpa using (List.mem_singleton.mp hx ▸ oi)
            · rw [charge]; omega

/-- Expiring one due slot frees it and realizes its report fold in either mode. -/
theorem expire_slot_raised {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (t u : engine.Ip B Q S F H) (cfg : u.config = s.config)
    (ttl : u.ttl = s.ttl) (hop : u.hop_limit = s.hop_limit)
    (now : Nat) (reports : engine.Reports) (row : Usize)
    (x : engine.Reassembly B) (e : IpSpec.Key × IpSpec.Reassembly) (sok : SlotOk bytes x e)
    (due : dueE (conf s.config Q S F H) now x = true)
    (rowS : row.val < S.val) (item : t.slots.items.val[row.val]? = some (some x))
    (free : reassembly.Ip.free_slot inst t row = ok u)
    (queue : List (engine.IcmpOutgoing B)) (ring : DequeProofs.Holds u.icmp queue)
    (room : queue.length + (raisedFor bytes inst s now u.error_credit.val reports [x]).1.length ≤ Q.val)
    (budget : u.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
      (raisedFor bytes inst s now u.error_credit.val reports [x]).1 < 2 ^ 64) :
    ∃ q v c extra, engine.Ip.expire_slot inst t row reports =
        ok { u with icmp := q, storage := v, error_credit := c } ∧
      DequeProofs.Holds q (queue ++ extra) ∧
      extra.map (outgoing bytes) = (raisedFor bytes inst s now u.error_credit.val reports [x]).1 ∧
      (∀ o ∈ extra, OutgoingIn bytes o) ∧
      c.val = (raisedFor bytes inst s now u.error_credit.val reports [x]).2 ∧
      v.val = u.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
        (raisedFor bytes inst s now u.error_credit.val reports [x]).1 := by
  cases reports with
  | Silent =>
    refine ⟨u.icmp, u.storage, u.error_credit, [], ?_, by simpa using ring,
      rfl, by simp, rfl, by simp [raisedFor, IpSpec.storageList]⟩
    simpa only [engine.Ip.expire_slot] using free
  | Send quote =>
    obtain ⟨gs, he, held_, rin, zh⟩ := sok
    obtain ⟨rep, repCall, -, repFam⟩ := expiry_report_spec bytes laws x gs
    have slotReport : engine.Ip.slot_report inst t row = ok rep := by
      unfold engine.Ip.slot_report
      rw [links_get_some t.slots row rowS x item, bind_ok]
      exact repCall
    have d : x.first.val + IpSpec.timeout (conf s.config Q S F H) (key x.key) ≤ now :=
      of_decide_eq_true due
    have one : raisedFor bytes inst s now u.error_credit.val (.Send quote) [x] =
        IpSpec.raised (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
          u.error_credit.val (rep.map (fun r => (reportView bytes r, pickOf inst s r))).toList := by
      simp only [raisedFor, duePicks, slotPicks_eq bytes inst s now x rep repCall,
        d, ↓reduceIte, List.append_nil]
    cases rep with
    | none =>
      simp only [one, Option.map_none, Option.toList_none, IpSpec.raised]
      refine ⟨u.icmp, u.storage, u.error_credit, [], ?_, by simpa using ring,
        rfl, by simp, rfl, by simp [IpSpec.storageList]⟩
      simp only [engine.Ip.expire_slot, slotReport, free, bind_ok]
    | some r =>
      obtain ⟨v6, z, hz, heq, hheld⟩ := repFam r rfl
      have hin : HeldIn bytes r.invoking := hheld (rin z hz).2
      have long : (if r.ipv6 then 40 else 16) ≤ (held bytes r.invoking).length := by
        have zh' := SlotOk.zero bytes ⟨gs, he, held_, rin, zh⟩ z hz
        rw [heq, v6]
        cases hv : keyV6 x.key <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at zh' ⊢ <;> omega
      simp only [Option.map_some, Option.toList_some] at one
      obtain ⟨q, v, c, extra, run, ring', map', in', cv, vv⟩ :=
        error_action_raised bytes laws s m rel u cfg ttl hop r hin long quote queue ring
          (by rw [← one]; exact room) (by rw [← one]; exact budget)
      refine ⟨q, v, c, extra, ?_, ring', by rw [one]; exact map', in',
        by rw [one]; exact cv, by rw [one]; exact vv⟩
      simp only [engine.Ip.expire_slot, slotReport, free, bind_ok]
      exact run

/-- The engine `t` after the first `k` positions of the slot chain of `s3`
(rows `R`, reassemblies `xs`, viewed as `ys`), raising `raisedFor`, with the
old ICMP queue `icmp0`. -/
def ExpireAt {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s3 : engine.Ip B Q S F H) (now c0 : Nat) (reports : engine.Reports)
    (R : List Nat) (xs : List (engine.Reassembly B)) (ys : List (IpSpec.Key × IpSpec.Reassembly))
    (icmp0 : List (engine.IcmpOutgoing B)) (k : Nat) (t : engine.Ip B Q S F H) : Prop :=
  ∃ l ch f q v c, t = { s3 with slots := l, slot_chain := ch, fragments := f, icmp := q,
                                storage := v, error_credit := c } ∧
    LinksOk l [ch] ∧
    ChainHolds l ch ((xs.take k).filter (fun r => !dueE (conf s.config Q S F H) now r) ++ xs.drop k) ∧
    (∃ RK, rowsOf l ch = RK ++ R.drop k ∧
      RK.length = ((xs.take k).filter (fun r => !dueE (conf s.config Q S F H) now r)).length) ∧
    LinksOk f (((xs.take k).filter (fun r => !dueE (conf s.config Q S F H) now r) ++ xs.drop k).map
      (fun r => r.fragments)) ∧
    List.Forall₂ (SlotIn bytes f)
      ((xs.take k).filter (fun r => !dueE (conf s.config Q S F H) now r) ++ xs.drop k)
      ((ys.take k).filter (fun e => !IpSpec.due (conf s.config Q S F H) now e) ++ ys.drop k) ∧
    (∃ os, DequeProofs.Holds q (icmp0 ++ os) ∧
      os.map (outgoing bytes) = (raisedFor bytes inst s now c0 reports (xs.take k)).1 ∧
      ∀ o ∈ os, OutgoingIn bytes o) ∧
    c.val = (raisedFor bytes inst s now c0 reports (xs.take k)).2 ∧
    v.val + slotCharges ((ys.take k).filter (IpSpec.due (conf s.config Q S F H) now)) =
      s3.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
        (raisedFor bytes inst s now c0 reports (xs.take k)).1

/-- Each prefix's raised messages fit within the charge of its due slots. -/
theorem raisedFor_le_slots {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (now c : Nat) (reports : engine.Reports)
    (xs : List (engine.Reassembly B)) (ys : List (IpSpec.Key × IpSpec.Reassembly))
    (ok_ : List.Forall₂ (SlotOk bytes) xs ys) :
    IpSpec.storageList IpSpec.IcmpOutgoing.storage (raisedFor bytes inst s now c reports xs).1 ≤
      slotCharges (ys.filter (IpSpec.due (conf s.config Q S F H) now)) := by
  cases reports with
  | Silent => simp [raisedFor, IpSpec.storageList]
  | Send quote =>
    have picked := duePicks_picked bytes laws s m rel now xs
      (fun r hr => by obtain ⟨e, -, _, _, _, hin, -⟩ := forall2_left ok_ r hr; exact hin)
      (fun r hr z hz => by
        obtain ⟨e, -, he⟩ := forall2_left ok_ r hr
        exact SlotOk.zero bytes he z hz)
    exact raised_le_slots bytes laws s now (quoteRule quote)
      (fun d => (quoteFor4_quoted d quote).1.length_le) s.ttl.val s.hop_limit.val xs ys c ok_ picked

/-- Preserving every other fragment chain preserves their arranged views. -/
theorem slotIn_free {F : Usize} (f f' : types.Links (engine.Fragment B) F)
    (xs : List (engine.Reassembly B)) (ys : List (IpSpec.Key × IpSpec.Reassembly))
    (p : Nat) (h : List.Forall₂ (SlotIn bytes f) xs ys)
    (others : ∀ q (hq : q < xs.length), q ≠ p → ∀ fs,
      ChainHolds f xs[q].fragments fs → ChainHolds f' xs[q].fragments fs) :
    List.Forall₂ (SlotIn bytes f') (xs.eraseIdx p) (ys.eraseIdx p) := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]
  apply List.rel_append
  · apply List.forall₂_of_length_eq_of_get (by simp [h.length_eq])
    intro j hj hy
    simp only [List.get_eq_getElem, List.getElem_take]
    have jx : j < xs.length := by simp at hj; omega
    have jy : j < ys.length := by rw [← h.length_eq]; exact jx
    obtain ⟨fs, hold, arr, hin⟩ := h.get jx jy
    refine ⟨fs, others j jx (by simp at hj; omega) fs hold, arr, hin⟩
  · apply List.forall₂_of_length_eq_of_get (by simp [h.length_eq])
    intro j hj hy
    simp only [List.get_eq_getElem, List.getElem_drop]
    have jx : p + 1 + j < xs.length := by simp at hj; omega
    have jy : p + 1 + j < ys.length := by rw [← h.length_eq]; exact jx
    obtain ⟨fs, hold, arr, hin⟩ := h.get jx jy
    exact ⟨fs, others (p + 1 + j) jx (by omega) fs hold, arr, hin⟩

private theorem eraseIdx_append_cons {α : Type} (pre post : List α) (x : α) :
    (pre ++ x :: post).eraseIdx pre.length = pre ++ post := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]
  simp

private theorem filter_take_succ {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (hk : k < xs.length) :
    (xs.take (k + 1)).filter p = (xs.take k).filter p ++ (if p xs[k] then [xs[k]] else []) := by
  rw [List.take_succ_eq_append_getElem hk, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

/-- Before the loop, the tick's state `s3` (clock moved, credits refilled)
is `ExpireAt` position 0. -/
theorem expireAt_start {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (now : U64) (c0 sc : U64)
    (xs : List (engine.Reassembly B)) (holds : ChainHolds s.slots s.slot_chain xs)
    (inSlots : List.Forall₂ (SlotIn bytes s.fragments) xs m.slots)
    (okF : LinksOk s.fragments (xs.map (fun r => r.fragments)))
    (icmp0 : List (engine.IcmpOutgoing B)) (ring : DequeProofs.Holds s.icmp icmp0)
    (reports : engine.Reports) :
    ExpireAt bytes inst s { s with now := now, error_credit := c0, error_send_credit := sc } now.val
      c0.val reports (rowsOf s.slots s.slot_chain) xs m.slots icmp0 0
      { s with now := now, error_credit := c0, error_send_credit := sc } := by
  refine ⟨s.slots, s.slot_chain, s.fragments, s.icmp, s.storage, c0, rfl, ?_⟩
  simp only [List.take_zero, List.drop_zero, List.filter_nil, List.nil_append,
    raisedFor_nil, IpSpec.storageList, Admission.charge_nil,
    Nat.add_zero]
  exact ⟨rel.slots.1, holds, ⟨[], rfl, rfl⟩, okF, inSlots,
    ⟨[], by simpa using ring, rfl, by simp⟩, trivial, trivial⟩

/-- Reading the next row before expiry advances the invariant by one position. -/
theorem expireAt_step {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (now c0 sc : U64) (xs : List (engine.Reassembly B))
    (holds : ChainHolds s.slots s.slot_chain xs) (sok : List.Forall₂ (SlotOk bytes) xs m.slots)
    (icmp0 : List (engine.IcmpOutgoing B)) (reports : engine.Reports)
    (queueBound : icmp0.length ≤ Q.val)
    (room : (raisedFor bytes inst s now.val c0.val reports xs).1.length ≤ Q.val - icmp0.length)
    (k : Nat) (row : Usize) (t : engine.Ip B Q S F H) (kx : k < xs.length)
    (hr : (rowsOf s.slots s.slot_chain)[k]? = some row.val)
    (inv : ExpireAt bytes inst s { s with now := now, error_credit := c0, error_send_credit := sc }
      now.val c0.val reports (rowsOf s.slots s.slot_chain) xs m.slots icmp0 k t) :
    ∃ nx b u, types.Links.impl.next t.slots row = ok nx ∧
      engine.Ip.slot_due_at inst t row now = ok b ∧
      (if b then engine.Ip.expire_slot inst t row reports else ok t) = ok u ∧
      ExpireAt bytes inst s { s with now := now, error_credit := c0, error_send_credit := sc }
        now.val c0.val reports (rowsOf s.slots s.slot_chain) xs m.slots icmp0 (k + 1) u ∧
      (k + 1 < xs.length → (rowsOf s.slots s.slot_chain)[k + 1]? = some nx.val) := by
  let cfg := conf s.config Q S F H
  let kept := (xs.take k).filter (fun r => !dueE cfg now.val r)
  let keptE := (m.slots.take k).filter (fun e => !IpSpec.due cfg now.val e)
  let current := kept ++ xs.drop k
  let views := keptE ++ m.slots.drop k
  have ky : k < m.slots.length := by rw [← sok.length_eq]; exact kx
  have dx := List.drop_eq_getElem_cons kx
  have dy := List.drop_eq_getElem_cons ky
  obtain ⟨l, ch, f, q, v, c, ht, okS, holdS, ⟨rk, rows, rkl⟩, okF, inSlots,
    ⟨os, queue, mapped, outIn⟩, credit, storage⟩ := inv
  dsimp only at ht storage
  change v.val + slotCharges ((m.slots.take k).filter (IpSpec.due cfg now.val)) =
    s.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
      (raisedFor bytes inst s now.val c0.val reports (xs.take k)).1 at storage
  have okSt : LinksOk t.slots [t.slot_chain] := by simpa only [ht] using okS
  have holdSt : ChainHolds t.slots t.slot_chain current := by simpa only [ht] using holdS
  have okFt : LinksOk t.fragments (current.map (fun r => r.fragments)) := by
    simpa only [ht] using okF
  have inSt : List.Forall₂ (SlotIn bytes t.fragments) current views := by
    simpa only [ht] using inSlots
  have keptLen : kept.length = keptE.length := by
    have := inSt.length_eq
    simp only [current, views, List.length_append, List.length_drop] at this
    have := sok.length_eq
    omega
  have curLen : kept.length < current.length := by
    simp only [current, List.length_append, List.length_drop]; omega
  have viewLen : kept.length < views.length := by
    simp only [views, List.length_append, List.length_drop]; omega
  have curGet : current[kept.length] = xs[k] := by
    simp only [current, dx, List.getElem_append_right («as» := kept) (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  have viewGet : views[kept.length] = m.slots[k] := by
    simp only [views, dy, keptLen, List.getElem_append_right («as» := keptE) (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  have rowLen : k < (rowsOf s.slots s.slot_chain).length := by
    simpa only [rowsOf, chainRows_length, holds.length] using kx
  have rowGet : (rowsOf s.slots s.slot_chain)[k] = row.val := by
    simpa only [List.getElem?_eq_getElem rowLen, Option.some.injEq] using hr
  have dr : (rowsOf s.slots s.slot_chain).drop k =
      row.val :: (rowsOf s.slots s.slot_chain).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons rowLen, rowGet]
  have rowst : rowsOf t.slots t.slot_chain = rk ++ row.val ::
      (rowsOf s.slots s.slot_chain).drop (k + 1) := by simpa only [ht, dr] using rows
  have atRow : (rowsOf t.slots t.slot_chain)[kept.length]? = some row.val := by
    rw [rowst, ← rkl]; simp
  have rowS : row.val < S.val := by
    have := okSt.below row.val (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.mem_of_getElem? atRow)
    have := okSt.fresh
    omega
  obtain ⟨r, rr, item⟩ := holdSt.items kept.length curLen
  rw [atRow] at rr
  cases rr
  rw [curGet] at item
  obtain ⟨nx, hnx, nxv⟩ := links_next_spec t.slots row rowS
  have nextRow : k + 1 < xs.length → (rowsOf s.slots s.slot_chain)[k + 1]? = some nx.val := by
    intro h
    have successor := chain_succ t.slots t.slot_chain kept.length
      (by rw [holdSt.length]; simp only [current, List.length_append, List.length_drop]; omega)
      row.val atRow
    have rowsT : rowsOf t.slots t.slot_chain = rk ++ (rowsOf s.slots s.slot_chain).drop k := by
      simpa only [ht] using rows
    rw [rowsT, ← rkl] at successor
    simpa only [List.getElem?_append_right (l₁ := rk) (i := rk.length + 1) (by omega), Nat.add_sub_cancel_left,
      List.getElem?_drop, nxv] using successor
  have dueCall : engine.Ip.slot_due_at inst t row now = ok (dueE cfg now.val xs[k]) := by
    unfold engine.Ip.slot_due_at
    rw [links_get_some t.slots row rowS xs[k] item, bind_ok]
    change engine.Ip.slot_due inst t xs[k] now = _
    rw [slot_due_spec]
    simp only [ht]
    rfl
  have slotOk : SlotOk bytes xs[k] m.slots[k] := sok.get kx ky
  obtain ⟨gs, he, held_, rin, zh⟩ := slotOk
  have dueView : IpSpec.due cfg now.val m.slots[k] = dueE cfg now.val xs[k] := by
    rw [he, due_slot]; rfl
  have raisedNext : raisedFor bytes inst s now.val c0.val reports (xs.take (k + 1)) =
      ((raisedFor bytes inst s now.val c0.val reports (xs.take k)).1 ++
        (raisedFor bytes inst s now.val c.val reports [xs[k]]).1,
       (raisedFor bytes inst s now.val c.val reports [xs[k]]).2) := by
    rw [List.take_succ_eq_append_getElem kx, raisedFor_append, ← credit]
  cases hd : dueE cfg now.val xs[k] with
  | false =>
    -- Retaining this slot moves it to the kept prefix without changing the state.
    have nd : ¬ xs[k].first.val + IpSpec.timeout cfg (key xs[k].key) ≤ now.val :=
      of_decide_eq_false hd
    have one : raisedFor bytes inst s now.val c.val reports [xs[k]] = ([], c.val) := by
      have nd' : ¬ xs[k].first.val + IpSpec.timeout (conf s.config Q S F H)
          (key xs[k].key) ≤ now.val := nd
      cases reports <;> simp [raisedFor, duePicks, slotPicks, nd', IpSpec.raised]
    have same : raisedFor bytes inst s now.val c0.val reports (xs.take (k + 1)) =
        raisedFor bytes inst s now.val c0.val reports (xs.take k) := by
      rw [raisedNext, one, List.append_nil, credit]
    have keep : (xs.take (k + 1)).filter (fun r => !dueE cfg now.val r) = kept ++ [xs[k]] := by
      rw [filter_take_succ _ xs k kx, hd]; rfl
    have keepE : (m.slots.take (k + 1)).filter (fun e => !IpSpec.due cfg now.val e) =
        keptE ++ [m.slots[k]] := by
      rw [filter_take_succ _ m.slots k ky, dueView, hd]; rfl
    have sameSlots : (xs.take (k + 1)).filter (fun r => !dueE cfg now.val r) ++
        xs.drop (k + 1) = current := by
      rw [keep]; simp only [current, dx, List.append_assoc, List.singleton_append]
    have sameViews : (m.slots.take (k + 1)).filter (fun e => !IpSpec.due cfg now.val e) ++
        m.slots.drop (k + 1) = views := by
      rw [keepE]; simp only [views, dy, List.append_assoc, List.singleton_append]
    have sameFreed : slotCharges ((m.slots.take (k + 1)).filter (IpSpec.due cfg now.val)) =
        slotCharges ((m.slots.take k).filter (IpSpec.due cfg now.val)) := by
      rw [filter_take_succ _ m.slots k ky, dueView, hd]
      simp
    refine ⟨nx, false, t, hnx, by rw [dueCall, hd], rfl, ?_, nextRow⟩
    refine ⟨l, ch, f, q, v, c, ht, okS, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sameSlots]; exact holdS
    · refine ⟨rk ++ [row.val], ?_, ?_⟩
      · simpa only [ht, List.append_assoc, List.singleton_append] using rowst
      · rw [keep, List.length_append, List.length_append, rkl]; rfl
    · rw [sameSlots]; exact okF
    · rw [sameSlots, sameViews]; exact inSlots
    · exact ⟨os, queue, by rw [same]; exact mapped, outIn⟩
    · rw [same]; exact credit
    · rw [same, sameFreed]; exact storage
  | true =>
    -- Free the due slot and retain every other fragment chain.
    have keep : (xs.take (k + 1)).filter (fun r => !dueE cfg now.val r) = kept := by
      rw [filter_take_succ _ xs k kx, hd]; simp only [Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]; rfl
    have keepE : (m.slots.take (k + 1)).filter (fun e => !IpSpec.due cfg now.val e) = keptE := by
      rw [filter_take_succ _ m.slots k ky, dueView, hd]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]; rfl
    have erased : current.eraseIdx kept.length = kept ++ xs.drop (k + 1) := by
      unfold current
      rw [dx, eraseIdx_append_cons]
    have erasedE : views.eraseIdx kept.length = keptE ++ m.slots.drop (k + 1) := by
      unfold views
      rw [keptLen, dy, eraseIdx_append_cons]
    have allSlots : slotCharges m.slots ≤ s.storage.val := by
      rw [← rel.storage]
      unfold slotCharges IpSpec.Machine.storage
      omega
    have singleLe : 1 + (m.slots[k]).1.storage + (m.slots[k]).2.storage ≤ slotCharges m.slots := by
      have h := Admission.le_charge_of_mem (fun e : IpSpec.Key × IpSpec.Reassembly =>
        1 + (e.1.storage + e.2.storage)) (List.getElem_mem ky)
      change 1 + ((m.slots[k]).1.storage + (m.slots[k]).2.storage) ≤ slotCharges m.slots at h
      omega
    have small : 1 + (slot bytes xs[k] gs).1.storage + (slot bytes xs[k] gs).2.storage < 2 ^ 64 := by
      have bound : s.storage.val < 2 ^ 64 := by scalar_tac
      rw [← he]; omega
    obtain ⟨charge, chargeCall, chargeVal⟩ := slot_storage_spec bytes
      inst.coreconvertAsRefSelfSliceU8Inst xs[k] gs rin held_ small
    have chargeView : charge.val = 1 + (m.slots[k]).1.storage + (m.slots[k]).2.storage := by
      rw [he]; exact chargeVal
    have freedNext : slotCharges ((m.slots.take (k + 1)).filter (IpSpec.due cfg now.val)) =
        slotCharges ((m.slots.take k).filter (IpSpec.due cfg now.val)) + charge.val := by
      rw [filter_take_succ _ m.slots k ky, dueView, hd]
      simp only [↓reduceIte, slotCharges, IpSpec.storageList, Admission.charge_append,
        Admission.charge_cons, Admission.charge_nil]
      omega
    have freedLe : slotCharges ((m.slots.take (k + 1)).filter (IpSpec.due cfg now.val)) ≤
        s.storage.val := by
      apply Nat.le_trans (Admission.charge_sublist_le _
        (List.filter_sublist.trans (List.take_sublist (k + 1) m.slots))) allSlots
    have le : charge.val ≤ t.storage.val := by
      rw [ht]; dsimp only
      rw [freedNext] at freedLe
      omega
    have atSlot : SlotIn bytes t.fragments xs[k] m.slots[k] := by
      simpa only [List.get_eq_getElem, curGet, viewGet] using inSt.get curLen viewLen
    obtain ⟨fs, holdF, -, -⟩ := atSlot
    obtain ⟨l', ch', f', w, free, okS', holdS', rows', okF', others, wv⟩ :=
      free_slot_spec inst t current kept.length curLen okSt holdSt okFt fs
        (by rw [curGet]; exact holdF) row atRow charge (by rw [curGet]; exact chargeCall) le
    let u : engine.Ip B Q S F H :=
      { t with slots := l', slot_chain := ch', fragments := f', storage := w }
    have newIn := slotIn_free bytes t.fragments f' current views kept.length inSt others
    -- The whole loop's queue bound and the prefix's released storage cover this report.
    have bounded : w.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
        (raisedFor bytes inst s now.val c.val reports [xs[k]]).1 ≤ s.storage.val := by
      have raisedLe := raisedFor_le_slots bytes laws s m rel now.val c0.val reports
        (xs.take (k + 1)) (m.slots.take (k + 1)) (List.forall₂_take (k + 1) sok)
      rw [raisedNext] at raisedLe
      rw [freedNext] at raisedLe
      rw [IpSpec.storageList_append] at raisedLe
      simp only [ht] at wv
      omega
    have roomStep : (icmp0 ++ os).length +
        (raisedFor bytes inst s now.val c.val reports [xs[k]]).1.length ≤ Q.val := by
      have all := raisedFor_append bytes inst s now.val c0.val reports
        (xs.take (k + 1)) (xs.drop (k + 1))
      rw [List.take_append_drop] at all
      rw [all, raisedNext] at room
      simp only [List.length_append] at room ⊢
      have lm := congrArg List.length mapped
      simp only [List.length_map] at lm
      omega
    have finish : ∀ q' v' c' extra,
        DequeProofs.Holds q' ((icmp0 ++ os) ++ extra) →
        extra.map (outgoing bytes) = (raisedFor bytes inst s now.val c.val reports [xs[k]]).1 →
        (∀ o ∈ extra, OutgoingIn bytes o) →
        c'.val = (raisedFor bytes inst s now.val c.val reports [xs[k]]).2 →
        v'.val = w.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage
          (raisedFor bytes inst s now.val c.val reports [xs[k]]).1 →
        ExpireAt bytes inst s { s with now := now, error_credit := c0, error_send_credit := sc }
          now.val c0.val reports (rowsOf s.slots s.slot_chain) xs m.slots icmp0 (k + 1)
          { u with icmp := q', storage := v', error_credit := c' } := by
      intro q' v' c' extra ring' map' in' cv vv
      refine ⟨l', ch', f', q', v', c', ?_, okS', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [u, ht]
      · rw [keep, ← erased]; exact holdS'
      · refine ⟨rk, ?_, ?_⟩
        · rw [rows', rowst, ← rkl, eraseIdx_append_cons]
        · rw [keep]; exact rkl
      · rw [keep, ← erased]; exact okF'
      · rw [keep, keepE, ← erased, ← erasedE]; exact newIn
      · refine ⟨os ++ extra, by simpa only [List.append_assoc] using ring', ?_, ?_⟩
        · rw [List.map_append, mapped, map', raisedNext]
        · intro o ho
          rcases List.mem_append.mp ho with ho | ho
          · exact outIn o ho
          · exact in' o ho
      · rw [raisedNext]; exact cv
      · rw [raisedNext, freedNext]
        dsimp only
        rw [IpSpec.storageList_append]
        simp only [ht] at wv
        omega
    obtain ⟨q', v', c', extra, run, ring', map', in', cv, vv⟩ :=
      expire_slot_raised bytes laws s m rel t u (by simp only [u, ht])
        (by simp only [u, ht]) (by simp only [u, ht]) now.val reports row xs[k] m.slots[k]
        ⟨gs, he, held_, rin, zh⟩ hd rowS item free (icmp0 ++ os)
        (by simpa only [u, ht] using queue) (by simpa only [u, ht] using roomStep)
        (by simp only [u, ht]
            have bound : s.storage.val < 2 ^ 64 := by scalar_tac
            omega)
    exact ⟨nx, true, _, hnx, by rw [dueCall, hd], run,
      finish q' v' c' extra ring' (by simpa only [u, ht] using map') in'
        (by simpa only [u, ht] using cv) (by simpa only [u, ht] using vv), nextRow⟩

/-- `expire_slots`' loop from chain position `k` to the end, on the state
`s3` the tick reached from `s` (under `Rel`, at `m`) by moving the clock to
`now` and refilling the credits to `c0`: it keeps `ExpireAt`. The ICMP queue
has a row for every message the whole loop raises. -/
theorem expire_slots_loop_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (now : U64) (c0 sc : U64)
    (xs : List (engine.Reassembly B)) (holds : ChainHolds s.slots s.slot_chain xs)
    (sok : List.Forall₂ (SlotOk bytes) xs m.slots)
    (icmp0 : List (engine.IcmpOutgoing B)) (ring : DequeProofs.Holds s.icmp icmp0)
    (reports : engine.Reports)
    (room : icmp0.length + (raisedFor bytes inst s now.val c0.val reports xs).1.length ≤ Q.val) :
    ∀ j (k row : Usize) (t : engine.Ip B Q S F H),
      k.val + j = xs.length →
      (k.val < xs.length → (rowsOf s.slots s.slot_chain)[k.val]? = some row.val) →
      ExpireAt bytes inst s { s with now := now, error_credit := c0, error_send_credit := sc } now.val
        c0.val reports (rowsOf s.slots s.slot_chain) xs m.slots icmp0 k.val t →
      ∃ t', engine.Ip.expire_slots_loop inst t now reports row k s.slot_chain.len = ok t' ∧
        ExpireAt bytes inst s { s with now := now, error_credit := c0, error_send_credit := sc } now.val
          c0.val reports (rowsOf s.slots s.slot_chain) xs m.slots icmp0 xs.length t' := by
  intro j
  induction j with
  | zero =>
    intro k row t hk _ inv
    have len := holds.length
    have nk : ¬ k < s.slot_chain.len := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      omega
    refine ⟨t, ?_, ?_⟩
    · rw [engine.Ip.expire_slots_loop]; simp only [nk, ↓reduceIte]
    · have ke : k.val = xs.length := by omega
      rwa [← ke]
  | succ j ih =>
    intro k row t hk hr inv
    have kx : k.val < xs.length := by omega
    have lt : k < s.slot_chain.len := (UScalar.lt_equiv _ _).mpr (by rw [holds.length]; omega)
    obtain ⟨nx, b, u, hnx, dueCall, step, inv', nextRow⟩ :=
      expireAt_step bytes laws s m rel now c0 sc xs holds sok icmp0 reports ring.2.1 (by omega)
        k.val row t kx (hr kx) inv
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have k1v : k1.val = k.val + 1 := by simpa using hk1v
    obtain ⟨t', run, final⟩ := ih k1 nx u (by omega) (by rw [k1v]; exact nextRow)
      (by rw [k1v]; exact inv')
    refine ⟨t', ?_, final⟩
    rw [engine.Ip.expire_slots_loop]
    simp only [lt, ↓reduceIte, hnx, dueCall, bind_ok, step, hk1, run]

end ExpireSlots

end IpRust

#print axioms IpRust.duePicks_append
#print axioms IpRust.raised_append
#print axioms IpRust.raisedFor_nil
#print axioms IpRust.raisedFor_append
#print axioms IpRust.error_action_raised
#print axioms IpRust.expire_slot_raised
#print axioms IpRust.raisedFor_le_slots
#print axioms IpRust.slotIn_free
#print axioms IpRust.eraseIdx_append_cons
#print axioms IpRust.filter_take_succ
#print axioms IpRust.expireAt_start
#print axioms IpRust.expireAt_step
#print axioms IpRust.expire_slots_loop_spec
