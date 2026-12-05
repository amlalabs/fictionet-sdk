import DnsEngine.Lemmas.Resolver.LogStepBase
import DnsEngine.Lemmas.Resolver.ReleaseUnsent
import DnsEngine.Effect.Lib.DnsUnsend
import DnsEngine.Effect.Lib.DnsLoseConnection
import DnsEngine.Effect.Lib.RouteIsTcp
import DnsEngine.Effect.Lookup.Lose
import DnsEngine.Effect.Lookup.LoseAll
import DnsEngine.Effect.Table.Remove
import DnsEngine.Effect.Table.DropWhere

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open DnsResolverInv DnsEngineCancel
open Classical

variable {L S A C Q P X : Usize}
/-- What a new queue `ys` keeps of the old queue `xs` that `Inv2` reads: its
queries were all queued before, its UDP queries are the same, no lookup has
more queries, its failures were there, and a TCP count goes down at most by
the queries that left. -/
structure QueueKept (s s' : Dns L S A C Q P X) (ys xs : List Queued) : Prop where
  holds : QueueProofs.Holds s.output xs
  queries : ∀ y ∈ ys, isQuery y = true → y ∈ xs
  qsends : ∀ hh d t, ys.filterMap (qsendOf hh d t) = xs.filterMap (qsendOf hh d t)
  work : ∀ hh, ys.countP (qIs hh) ≤ xs.countP (qIs hh)
  fails : ∀ hh why, Queued.Failed hh why ∈ ys → Queued.Failed hh why ∈ xs
  tcp : ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s'.lookups)[i]? = some x →
    ∀ j (hj : j < S.val), j < cntOf y.request → ∀ T,
      (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
        T + xs.countP (qTcpTo s y.request.handle (serverOf y.request j hj)) →
      (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
        T + ys.countP (qTcpTo s y.request.handle (serverOf y.request j hj))


/-- The general frame: the same slots, rows that keep what `Inv2` reads, the
same clock, and a queue whose queries were all queued before and whose UDP
queries are the same. -/
theorem Inv2.general {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hord : s'.lookups.order = s.lookups.order)
    (hcnt : s'.lookups.count = s.lookups.count) (hrows : RowsSame s.lookups.rows s'.lookups.rows)
    (hnow : s'.now = s.now)
    (hgood : ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s'.lookups)[i]? = some x →
      RowGood s.config (lifeOf tr y.request.handle) y → RowGood s.config (lifeOf tr y.request.handle) x)
    (hq : ∀ ys, QueueProofs.Holds s'.output ys → ∃ xs, QueueKept s s' ys xs)
    (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hsl : SlotsOk s'.lookups := by
    obtain ⟨a, b, c⟩ := h.slots; exact ⟨by rw [hcnt]; exact a, by rw [hord]; exact b, by rw [hord]; exact c⟩
  have hpos : ∀ i : Nat, ∀ x, (live s'.lookups)[i]? = some x → ∃ y, (live s.lookups)[i]? = some y ∧
      SameRow y x := by
    intro i x hx
    rw [live_getElem? _ hsl] at hx
    split at hx
    · rename_i hi
      unfold rowAt at hx
      rw [hord] at hx
      cases ho : s.lookups.order.val[i]? with
      | none => rw [ho] at hx; cases hx
      | some o =>
        rw [ho] at hx
        have hoL : o.val < L.val := h.slots.2.2 o (List.mem_of_getElem? ho)
        have hx' := (List.getElem?_eq_some_iff.mp hx).2
        refine ⟨s.lookups.rows.val[o.val]'(by rw [s.lookups.rows.property]; exact hoL), ?_, ?_⟩
        · rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hcnt]; exact hi))]
          unfold rowAt; rw [ho]; exact List.getElem?_eq_getElem _
        · rw [← hx']; exact hrows o.val hoL
    · cases hx
  have hpos' : ∀ i : Nat, ∀ y, (live s.lookups)[i]? = some y → ∃ x, (live s'.lookups)[i]? = some x ∧
      SameRow y x := by
    intro i y hy
    have hlen : (live s'.lookups).length = (live s.lookups).length := by
      rw [live_length _ hsl, live_length _ h.slots, hcnt]
    have hi : i < (live s'.lookups).length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y', hy', hr⟩ := hpos i _ (List.getElem?_eq_getElem hi)
    rw [hy] at hy'; cases hy'
    exact ⟨_, List.getElem?_eq_getElem hi, hr⟩
  have hto : ∀ x ∈ live s'.lookups, ∃ y ∈ live s.lookups, SameRow y x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, hy, hr⟩ := hpos i x hi
    exact ⟨y, List.mem_of_getElem? hy, hr⟩
  have hfrom : ∀ y ∈ live s.lookups, ∃ x ∈ live s'.lookups, SameRow y x := by
    intro y hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨x, hx, hr⟩ := hpos' i y hi
    exact ⟨x, List.mem_of_getElem? hx, hr⟩
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hconn.1, hconn.2]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  refine inv2_frame h (.dns .lookups :: .live :: .dns .output :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_)
  cases f with
  | slots => exact hsl
  | handles =>
    dsimp only [Inv2Fld.holds]
    have hmap : (live s'.lookups).map (fun a => a.request.handle) =
        (live s.lookups).map (fun a => a.request.handle) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map]
      cases hx : (live s'.lookups)[i]? with
      | none =>
        cases hy : (live s.lookups)[i]? with
        | none => rfl
        | some y =>
          obtain ⟨x, hx', -⟩ := hpos' i y hy
          rw [hx] at hx'; cases hx'
      | some x =>
        obtain ⟨y, hy, hr⟩ := hpos i x hx
        rw [hy]; simp [hr.request]
    have := h.handles
    rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
    rwa [hmap]
  | begun =>
    intro x hx
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.request]; exact h.begun y hy
  | servers =>
    intro x hx
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.request]; exact h.servers y hy
  | queries =>
    intro ys hys hh route id q opt hm
    obtain ⟨xs, hk⟩ := hq ys hys
    have hxs := hk.holds; have hin := hk.queries
    obtain ⟨y, hy, hyh, _hr24⟩ := h.queries xs hxs hh route id q opt (hin _ hm rfl)
    obtain ⟨hyq, hyr⟩ := _hr24
    obtain ⟨x, hx, hr⟩ := hfrom y hy
    refine ⟨x, hx, by rw [hr.request]; exact hyh, ?_⟩
    refine ⟨by rw [hyq]; unfold questionOf; rw [hr.request, hr.current], fun loc rem he => ?_⟩
    obtain ⟨j, hj, hjc, hje⟩ := hyr loc rem he
    exact ⟨j, hj, by rw [hr.request]; exact hjc, by rw [hr.request]; exact hje⟩
  | backoff =>
    intro ys hys hh d
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hf := hk.qsends
    have := h.backoff xs hxs hh d
    unfold recordOfServer at this ⊢
    rw [hnow, hf]; exact this
  | armed =>
    intro ys hys x hx j hj hjc t0 ht0
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hf := hk.qsends
    obtain ⟨y, hy, hr⟩ := hto x hx
    unfold recordOfServer at ht0
    rw [hnow, hf, hr.request] at ht0
    rw [hr.request] at hjc
    have := h.armed xs hxs y hy j hj hjc t0 (by unfold recordOfServer; exact ht0)
    simp only [hr.server_next]; exact this
  | counted =>
    intro ys hys x hx j hj hjc
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hf := hk.qsends
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.request]; exact hjc
    have := h.counted xs hxs y hy j hj hjc'
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.request]
    simp only [hr.udp_sends]
    exact this
  | strays =>
    intro ys hys x hx d hd
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hf := hk.qsends
    obtain ⟨y, hy, hr⟩ := hto x hx
    have := h.strays xs hxs y hy d (by rw [← hr.request]; exact hd)
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.request]
    exact this
  | sendsCap =>
    intro x hx j hj hjc
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.request]; exact hjc
    rw [hcfg]; simp only [hr.udp_sends]
    exact h.sendsCap y hy j hj hjc'
  | capped =>
    intro ys hys hh d hnl
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hf := hk.qsends
    have := h.capped xs hxs hh d (fun y hy => by
      obtain ⟨x, hx, hr⟩ := hfrom y hy
      rw [← hr.request]; exact hnl x hx)
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hcfg]
    exact this
  | worked =>
    intro ys hys x hx
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hc := hk.work
    obtain ⟨y, hy, hr⟩ := hto x hx
    have := h.worked xs hxs y hy
    have := hc y.request.handle
    have := hr.remaining_le
    rw [hcfg, hr.request]
    unfold workOf at *
    omega
  | workCap =>
    intro ys hys hh hnl
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hc := hk.work
    have := h.workCap xs hxs hh (fun y hy => by
      obtain ⟨x, hx, hr⟩ := hfrom y hy
      rw [← hr.request]; exact hnl x hx)
    have := hc hh
    rw [hcfg]
    unfold workOf at *
    omega
  | rowsGood =>
    intro x hx
    obtain ⟨i, hx'⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, hy, hr⟩ := hpos i x hx'
    rw [hcfg, hr.request]
    exact hgood i y x hy hx' (h.rowsGood y (List.mem_of_getElem? hy))
  | countedGe =>
    intro ys hys x hx j hj hjc
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hf := hk.qsends
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.request]; exact hjc
    have := h.countedGe xs hxs y hy j hj hjc'
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.request]
    simp only [hr.udp_sends]
    exact this
  | optOk =>
    intro ys hys x hx hreq
    obtain ⟨xs, hk⟩ := hq ys hys
    have hxs := hk.holds; have hin := hk.queries
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.request] at hreq ⊢
    obtain ⟨h1, h2⟩ := h.optOk xs hxs y hy hreq
    exact ⟨h1, fun r id q opt hm => h2 r id q opt (hin _ hm rfl)⟩
  | fails =>
    intro ys hys hh why hm
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have hfl := hk.fails
    rw [hcfg, hnow]; exact h.fails xs hxs hh why (hfl hh why hm)
  | tcpGe =>
    intro ys hys x hx j hj hjc
    obtain ⟨xs, hk⟩ := hq ys hys; have hxs := hk.holds; have htc := hk.tcp
    obtain ⟨i, hx'⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, hy, hr⟩ := hpos i x hx'
    have hjc' : j < cntOf y.request := by rw [← hr.request]; exact hjc
    have h1 := h.tcpGe xs hxs y (List.mem_of_getElem? hy) j hj hjc'
    have h2 := htc i y x hy hx' j hj hjc' _ h1
    rw [hqt, hr.request]
    exact h2
  | _ => exact absurd hf (by decide)

theorem RowsSame.refl (rows : Array (Pending S A) L) : RowsSame rows rows :=
  fun _ _ => {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem RowsSame.trans {a b c : Array (Pending S A) L} (h1 : RowsSame a b)
    (h2 : RowsSame b c) : RowsSame a c :=
  fun k hk => {
    request := (h2 k hk).request.trans (h1 k hk).request,
    current := (h2 k hk).current.trans (h1 k hk).current,
    server_next := (h2 k hk).server_next.trans (h1 k hk).server_next,
    udp_sends := (h2 k hk).udp_sends.trans (h1 k hk).udp_sends,
    remaining_le := Nat.le_trans (h2 k hk).remaining_le (h1 k hk).remaining_le }

theorem RowsSame.set (rows : Array (Pending S A) L) (slot : Usize)
    (hsl : slot.val < L.val) (p' : Pending S A)
    (hp : SameRow (rows.val[slot.val]'(by rw [rows.property]; exact hsl)) p') :
    RowsSame rows (Aeneas.Std.Array.set rows slot p') := by
  intro k hk
  simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
  split
  · rename_i he; subst he; exact hp
  · exact {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem qsends_drop_uses (key hh : U64) (d : Dns.Endpoint) (t : Nat) (xs : List Queued) :
    (xs.filter fun x => !usesKey key x).filterMap (qsendOf hh d t) =
      xs.filterMap (qsendOf hh d t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (!usesKey key x) = false → qsendOf hh d t x = none := by
      cases x with
      | Query h' r id' q' opt' => cases r <;> simp [usesKey, qsendOf]
      | _ => simp [usesKey]
    rw [List.filter_cons]
    split
    · rename_i hf
      simp only [List.filterMap_cons, ih]
    · rename_i hf
      simp only [List.filterMap_cons, hx (by simpa using hf), ih]

/-! ## A TCP query lost unsent gives its lookup the send back (`release_unsent`) -/

theorem iteT {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

theorem iteF {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

theorem live_rowOk' {cfg : Config P X} {sl : slots.Slots (Pending S A) L}
    (hok : RowsOk cfg sl.rows) (hsl : SlotsOk sl) (p : Pending S A) (hp : p ∈ live sl) :
    RowOk cfg p := by
  unfold live at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨o, ho, hrow⟩ := hp
  have hoL : o.val < L.val := hsl.2.2 o (List.mem_of_mem_take ho)
  rw [List.getElem?_eq_getElem (by rw [sl.rows.property]; exact hoL)] at hrow
  cases hrow
  exact hok o.val hoL

theorem RowGood.unsent {c : Config P X} {life : List (LEv S)} {p p' : Pending S A}
    {server : Nat} (hu : Unsent p p' server) (hg : RowGood c life p) : RowGood c life p' := by
  obtain ⟨⟨sent, sc, ts, rfl⟩, hts⟩ := hu
  refine {
    removedOk := hg.removedOk,
    unreach := hg.unreach,
    pref := (fun k hk => ?_),
    udpOnly := hg.udpOnly,
    attServers := hg.attServers,
    required := hg.required,
    asked := hg.asked,
    cntPos := hg.cntPos }
  obtain ⟨a1, a2, a3⟩ := hg.pref k hk
  refine ⟨a1, a2, ?_⟩
  have hkS : k.val < S.val := by have : cntOf p.request ≤ S.val := by unfold cntOf; omega
                                 omega
  unfold sentAt at a3 ⊢
  simp only at a3 ⊢
  split
  · rename_i ht
    rw [iteT ht] at a3
    have := hts k.val hkS
    simp only at this
    rw [List.getD_eq_getElem _ _ (by rw [ts.property]; exact hkS)] at ⊢
    rw [List.getD_eq_getElem _ _ (by rw [p.tcp_sends.property]; exact hkS)] at a3
    rw [this]; split <;> omega
  · rename_i ht
    rw [iteF ht] at a3
    exact a3

theorem sameRow_unsent {p p' : Pending S A} {server : Nat} (hu : Unsent p p' server) :
    SameRow p p' := by
  obtain ⟨⟨sent, sc, ts, rfl⟩, -⟩ := hu
  exact {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }

/-- RFC 1035 7.1 (board decision, option (a)): `unsend` at the server
`server_at` names takes one send off exactly the server at `remote`. -/
theorem unsend_server_at {cfg : Config P X} (p p' : Pending S A) (remote : Endpoint)
    (sv : Usize) (hsv : reply.server_at p remote = ok sv) (hok : RowOk cfg p)
    (hA : cfg.work_limit.val ≤ A.val) (hsrv : ServersOk p.request)
    (h : lookup.unsend p sv = ok p') :
    Unsent p p' sv.val ∧ ∀ j (hj : j < S.val), j < cntOf p.request →
      (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
        (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val -
          (if epOf remote = serverOf p.request j hj then 1 else 0) := by
  obtain ⟨-, hu⟩ := DnsResolverInv.unsend_row p sv hok hA p' h
  refine ⟨hu, fun j hj hjc => ?_⟩
  rw [hu.2 j hj]
  obtain ⟨k, hk, hkr, _hr18⟩ := DnsEngineTakeReplyServer.server_at_spec p remote
  obtain ⟨hbefore, hat⟩ := _hr18
  rw [hsv, ok_eq_ok] at hk
  subst hk
  have hcc : (if p.request.server_count < S then p.request.server_count else S).val = cntOf p.request := by
    unfold cntOf; split <;> scalar_tac
  by_cases he : epOf remote = serverOf p.request j hj
  · rw [iteT he]
    have hle : sv.val ≤ j := by
      by_contra hlt
      exact hbefore j hj (by omega) he.symm
    have hsvc : sv.val < cntOf p.request := by omega
    have hsvS : sv.val < S.val := by unfold cntOf at hsvc; omega
    have heq := hat hsvS (by omega)
    have : sv.val = j := hsrv _ _ hsvS hj hsvc hjc (heq.trans he)
    rw [iteT this.symm]
  · rw [iteF he]
    have hne : ¬ (j = sv.val) := by
      intro hjs
      subst hjs
      have hsvc : sv.val < (if p.request.server_count < S then p.request.server_count else S).val := by
        omega
      exact he (hat hj hsvc).symm
    rw [iteF hne, Nat.sub_zero]

/-- One output through `release_unsent`, position by position: a live row
whose handle the output's TCP query on the connection carries gives that
send back; every other row stays as it was. -/
theorem unsend1_live (key : U64) (remote : Endpoint)
    (sl sl1 : slots.Slots (Pending S A) L) (x : Queued)
    (h : Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1) (hsl : SlotsOk sl)
    (hd : (live sl).Pairwise (fun a b => a.request.handle ≠ b.request.handle)) :
    sl1.order = sl.order ∧ sl1.count = sl.count ∧
    (∀ k (hk : k < L.val), sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk) =
        sl.rows.val[k]'(by rw [sl.rows.property]; exact hk) ∨
      ∃ sv, reply.server_at (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) remote = ok sv ∧
        lookup.unsend (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) sv =
          ok (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk))) ∧
    ∀ (i : Nat) (y : Pending S A), (live sl)[i]? = some y → ∃ x1, (live sl1)[i]? = some x1 ∧
      (onKey key x = some y.request.handle →
        ∃ sv, reply.server_at y remote = ok sv ∧ lookup.unsend y sv = ok x1) ∧
      (onKey key x ≠ some y.request.handle → x1 = y) := by
  unfold Unsend1 at h
  split at h
  · rename_i hn
    subst h
    refine ⟨rfl, rfl, fun k hk => Or.inl rfl, fun i y hy => ⟨y, hy, fun he => ?_, fun _ => rfl⟩⟩
    rw [hn] at he; cases he
  · rename_i hh hk
    obtain ⟨t, t', rfl, _hr17⟩ := h; obtain ⟨ht, rfl⟩ := _hr17
    match (DnsEffect.Lib.dns_unsend_effect t t' hh remote).mp ht with
    | .missing (idx := idx) (find := find) (gone := gone) .. =>
      have hf := find_handle t.lookups hh _ find
      refine ⟨rfl, rfl, fun k hk => Or.inl rfl, fun i y hy => ⟨y, hy, fun he => ?_, fun _ => rfl⟩⟩
      exfalso
      rw [hk, Option.some.injEq] at he
      rw [live_getElem? _ hsl] at hy
      split at hy
      · rename_i hic
        have hle := hf.le
        have hge : ¬ (idx.val < t.lookups.count.val) := gone
        exact hf.before i (by omega) y hy he.symm
      · cases hy
    | .outside (find := find) (live := hlt) (locate := hslot) (out := out) .. =>
      exfalso
      obtain ⟨o, _, _, _hr13⟩ := rowAt_slot _ _ hsl _ _ (by scalar_tac) hslot
      obtain ⟨hsL, -⟩ := _hr13
      exact out (by scalar_tac)
    | .unsent (idx := at_) (slot := slot) (server := sv) (row := p) (row' := p2) (find := find) (live := hlt) (locate := hslot) (inside := hinside) (read := hp) (serve := hsv) (unsend := hp2) .. =>
      have hf := find_handle t.lookups hh _ find
      have hsL : slot.val < L.val := hinside
      obtain ⟨hsL', rfl⟩ := DnsResolverInv.rows_index _ _ _ hp
      dsimp only [DnsEffect.Lib.withRow]
      obtain ⟨o, ho, hso, _hr14⟩ := rowAt_slot _ _ hsl at_ slot (by scalar_tac) hslot
      obtain ⟨-, hrowAt⟩ := _hr14
      have hpl : (live t.lookups)[at_.val]? = some
          (t.lookups.rows.val[slot.val]'(by rw [t.lookups.rows.property]; exact hsL)) := by
        rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac)), hrowAt,
          List.getElem?_eq_getElem]
      obtain ⟨p0, hp0, hp0h⟩ := hf.found (by scalar_tac)
      have hp0e : p0 = t.lookups.rows.val[slot.val]'(by rw [t.lookups.rows.property]; exact hsL) := by
        rw [hrowAt, List.getElem?_eq_getElem] at hp0; exact (Option.some.inj hp0).symm
      subst hp0e
      have hlive : live { t.lookups with rows := Aeneas.Std.Array.set t.lookups.rows slot p2 } =
          (live t.lookups).set at_.val p2 := by
        have := set_live t.lookups hsl slot p2 at_.val o ho hso
        simp only [show at_.val < t.lookups.count.val by scalar_tac, ↓reduceIte] at this
        exact this
      refine ⟨rfl, rfl, fun k hk => ?_, fun i y hy => ?_⟩
      · simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
        split
        · rename_i hke; subst hke; exact Or.inr ⟨sv, hsv, hp2⟩
        · exact Or.inl rfl
      · rw [hlive]
        by_cases hia : i = at_.val
        · subst hia
          rw [hpl] at hy; cases hy
          refine ⟨p2, by simp [List.getElem?_set, (List.getElem?_eq_some_iff.mp hpl).1],
            fun _ => ⟨sv, hsv, hp2⟩, fun hne => absurd (by rw [hk, hp0h]) hne⟩
        · refine ⟨y, by rw [List.getElem?_set_ne (Ne.symm hia)]; exact hy, fun he => ?_, fun _ => rfl⟩
          exfalso
          rw [hk, Option.some.injEq] at he
          have hi' : i < (live t.lookups).length := (List.getElem?_eq_some_iff.mp hy).1
          have ha' : at_.val < (live t.lookups).length := (List.getElem?_eq_some_iff.mp hpl).1
          have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) hd ha' hi' hia
          have hyi : (live t.lookups)[i] = y := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hy)
          have hai : (live t.lookups)[at_.val] = _ :=
            Option.some.inj ((List.getElem?_eq_getElem ha').symm.trans hpl)
          rw [hyi, hai, hp0h] at this
          exact this he.symm

/-- The outputs `xs` through `release_unsent`: the table keeps its order,
every row keeps what `Inv2` reads but its TCP counts, and each live row's TCP
count to the server at `remote` goes down by its queries in `xs`. -/
theorem unsends_live {cfg : Config P X} (key : U64) (remote : Endpoint)
    (hA : cfg.work_limit.val ≤ A.val) :
    ∀ (xs : List Queued) (sl sl' : slots.Slots (Pending S A) L),
      Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl xs sl' → SlotsOk sl →
      RowsOk cfg sl.rows → (live sl).Pairwise (fun a b => a.request.handle ≠ b.request.handle) →
      (∀ p ∈ live sl, ServersOk p.request) →
      sl'.order = sl.order ∧ sl'.count = sl.count ∧
      (∀ k (hk : k < L.val), SameRow (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
        (sl'.rows.val[k]'(by rw [sl'.rows.property]; exact hk)) ∧
        ∀ {P' X' : Usize} (c : Config P' X') life,
          RowGood c life (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) →
          RowGood c life (sl'.rows.val[k]'(by rw [sl'.rows.property]; exact hk))) ∧
      ∀ (i : Nat) (y x : Pending S A), (live sl)[i]? = some y → (live sl')[i]? = some x →
        ∀ j (hj : j < S.val), j < cntOf y.request →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val -
              (if epOf remote = serverOf y.request j hj then
                xs.countP (fun z => decide (onKey key z = some y.request.handle)) else 0) := by
  intro xs
  induction xs with
  | nil =>
    intro sl sl' h _ _ _ _
    unfold Unsends at h; subst h
    refine ⟨rfl, rfl, fun k hk => ⟨{
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }, fun _ _ hg => hg⟩,
      fun i y x hy hx j hj hjc => ?_⟩
    rw [hy] at hx; cases hx
    simp
  | cons z xs ih =>
    intro sl sl' h hsl hok hd hsrv
    obtain ⟨sl1, h1, h2⟩ := h
    obtain ⟨o1, c1, hrow1, hpos1⟩ := unsend1_live key remote sl sl1 z h1 hsl hd
    -- each slot: unchanged, or the send given back
    have hslot : ∀ k (hk : k < L.val), SameRow (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
        (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk)) ∧
        RowOk cfg (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk)) ∧
        ∀ {P' X' : Usize} (c : Config P' X') life,
          RowGood c life (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) →
          RowGood c life (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk)) := by
      intro k hk
      rcases hrow1 k hk with he | ⟨sv, -, hu⟩
      · rw [he]
        exact ⟨{
          request := rfl, current := rfl, server_next := rfl,
          udp_sends := rfl, remaining_le := Nat.le_refl _ }, hok k hk, fun _ _ hg => hg⟩
      · obtain ⟨hok1, hun⟩ := DnsResolverInv.unsend_row _ sv (hok k hk) hA _ hu
        exact ⟨sameRow_unsent hun, hok1, fun _ _ hg => RowGood.unsent hun hg⟩
    have hsl1 : SlotsOk sl1 := by
      obtain ⟨a, b, c⟩ := hsl; exact ⟨by rw [c1]; exact a, by rw [o1]; exact b, by rw [o1]; exact c⟩
    have hok1 : RowsOk cfg sl1.rows := fun k hk => (hslot k hk).2.1
    -- the live rows of `sl1` are those of `sl`, position by position
    have hlen : (live sl1).length = (live sl).length := by
      rw [live_length _ hsl1, live_length _ hsl, c1]
    have hmap : ∀ (i : Nat) (x1 : Pending S A), (live sl1)[i]? = some x1 →
        ∃ y, (live sl)[i]? = some y ∧ SameRow y x1 := by
      intro i x1 hx1
      have hi : i < (live sl).length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hx1).1
      obtain ⟨x1', hx1', hc1, hc2⟩ := hpos1 i _ (List.getElem?_eq_getElem hi)
      rw [hx1] at hx1'; cases hx1'
      refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
      by_cases he : onKey key z = some (live sl)[i].request.handle
      · obtain ⟨sv, hsv, hu⟩ := hc1 he
        obtain ⟨-, hun⟩ := DnsResolverInv.unsend_row _ sv (live_rowOk' hok hsl _ (List.getElem_mem hi)) hA _ hu
        exact sameRow_unsent hun
      · rw [hc2 he]; exact {
        request := rfl,
        current := rfl,
        server_next := rfl,
        udp_sends := rfl,
        remaining_le := Nat.le_refl _ }
    have hd1 : (live sl1).Pairwise (fun a b => a.request.handle ≠ b.request.handle) := by
      have hm : (live sl1).map (fun a => a.request.handle) = (live sl).map (fun a => a.request.handle) := by
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map, List.getElem?_map]
        cases hx : (live sl1)[i]? with
        | none =>
          cases hy : (live sl)[i]? with
          | none => rfl
          | some y =>
            have := (List.getElem?_eq_some_iff.mp hy).1
            rw [← hlen] at this
            rw [List.getElem?_eq_getElem this] at hx; cases hx
        | some x1 =>
          obtain ⟨y, hy, hr⟩ := hmap i x1 hx
          rw [hy]; simp [hr.request]
      rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at hd ⊢
      rwa [hm]
    have hsrv1 : ∀ p ∈ live sl1, ServersOk p.request := by
      intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      obtain ⟨y, hy, hr⟩ := hmap i p hi
      rw [hr.request]; exact hsrv y (List.mem_of_getElem? hy)
    obtain ⟨o2, c2, hrow2, htcp2⟩ := ih sl1 sl' h2 hsl1 hok1 hd1 hsrv1
    refine ⟨o2.trans o1, c2.trans c1, fun k hk => ⟨?_, fun c life hg => (hrow2 k hk).2 c life
      ((hslot k hk).2.2 c life hg)⟩, fun i y x hy hx j hj hjc => ?_⟩
    · have _hs12 := (hslot k hk).1; have a1 := _hs12.request; have b1 := _hs12.current
      have c1' := _hs12.server_next; have d1 := _hs12.udp_sends; have e1 := _hs12.remaining_le
      have _hs11 := (hrow2 k hk).1; have a2 := _hs11.request; have b2 := _hs11.current
      have c2' := _hs11.server_next; have d2 := _hs11.udp_sends; have e2 := _hs11.remaining_le
      exact {
        request := a2.trans a1,
        current := b2.trans b1,
        server_next := c2'.trans c1',
        udp_sends := d2.trans d1,
        remaining_le := Nat.le_trans e2 e1 }
    · obtain ⟨x1, hx1, hc1, hc2⟩ := hpos1 i y hy
      have hyx1 : SameRow y x1 := by
        obtain ⟨y', hy', hr'⟩ := hmap i x1 hx1
        rw [hy] at hy'; cases hy'; exact hr'
      have hjc1 : j < cntOf x1.request := by rw [hyx1.1]; exact hjc
      have hb := htcp2 i x1 x hx1 hx j hj hjc1
      rw [show serverOf x1.request j hj = serverOf y.request j hj by unfold serverOf; rw [hyx1.1],
        hyx1.1] at hb
      rw [List.countP_cons]
      by_cases he : onKey key z = some y.request.handle
      · obtain ⟨sv, hsv, hu⟩ := hc1 he
        obtain ⟨-, hb1⟩ := unsend_server_at y x1 remote sv hsv (live_rowOk' hok hsl y (List.mem_of_getElem? hy))
          hA (hsrv y (List.mem_of_getElem? hy)) hu
        have := hb1 j hj hjc
        simp only [he, decide_true, ↓reduceIte] at ⊢
        split
        · rename_i hep
          rw [iteT hep] at hb this
          omega
        · rename_i hep
          rw [iteF hep] at hb this
          omega
      · have hx1y := hc2 he
        subst hx1y
        simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ⊢
        exact hb

/-- `lose`: the transmissions on the connection leave the row; nothing that
`RowGood` reads changes but those in flight, which only shrink. -/
theorem lose_keep (p p' : Pending S A) (key now : U64) (h : lookup.lose p key now = ok p') :
    Keep p p' ∧ SameRow p p' := by
  match (DnsEffect.Lookup.lose_effect p p' key now).mp h with
  | .keep .. =>
    exact ⟨Keep.of, {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }⟩
  | .drop (c := c) (rows := rows) (rm := rm) .. =>
    obtain ⟨c', hrm, hcv⟩ := DnsEffect.Table.remove_spec Attempt.Insts.CoreMarkerCopy
      table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count key
      (fun a => DnsEffect.Lib.routeIsTcp a.route key)
      (fun a _ => DnsEffect.Lib.route_is_tcp_eq a.route key)
    rw [rm, ok.injEq, Prod.mk.injEq] at hrm
    obtain ⟨rfl, rfl⟩ := hrm
    refine ⟨Keep.of (h7 := fun x hx => ?_), {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }⟩
    unfold attList at hx ⊢
    simp only at hx
    rw [DnsEffect.Table.removed_val, hcv, List.take_append_of_le_length (le_refl _),
      List.take_of_length_le (le_refl _)] at hx
    unfold DnsEffect.Table.kept DnsEffect.Table.live at hx
    exact (List.mem_filter.mp hx).1

theorem Keep.trans {a b c : Pending S A} (h1 : Keep a b) (h2 : Keep b c) : Keep a c :=
  { request := h2.request.trans h1.request,
    removed := h2.removed.trans h1.removed,
    preferred := h2.preferred.trans h1.preferred,
    tcp := h2.tcp.trans h1.tcp,
    tcp_sends := h2.tcp_sends.trans h1.tcp_sends,
    udp_sends := h2.udp_sends.trans h1.udp_sends,
    edns := h2.edns.trans h1.edns,
    attempts_sub := fun x hx => h1.attempts_sub x (h2.attempts_sub x hx) }

/-- The rounds of `lose_all`: every row keeps what `Inv2` reads (`RowsSame`)
and what `Keep` names. -/
theorem loseFrom_keep {key now : U64} {sl : slots.Slots (Pending S A) L} {at_ : Usize}
    {rows : Array (Pending S A) L} (h : DnsEffect.Lookup.LoseFrom key now sl at_ rows) :
    RowsSame sl.rows rows ∧ ∀ k (hk : k < L.val),
      Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
        (rows.val[k]'(by rw [rows.property]; exact hk)) := by
  induction h with
  | done _ => exact ⟨RowsSame.refl _, fun k hk => Keep.of⟩
  | past _ _ _ _ ih => exact ih
  | stale _ _ _ _ _ _ ih => exact ih
  | @lose s at_ at1 rows o q0 q _ _ _ good row lost _ _ ih =>
    obtain ⟨h1, h4⟩ := ih
    have hsl : (UScalar.cast .Usize o : Usize).val < L.val := by
      have : (UScalar.cast .Usize o : Usize).val = o.val := by scalar_tac
      omega
    have hks := lose_keep _ q key now lost
    obtain ⟨_hs, hq0⟩ := DnsResolverInv.rows_index _ _ _ row
    rw [hq0] at hks
    refine ⟨(RowsSame.set _ _ hsl _ hks.2).trans h1, fun k hk => ?_⟩
    have ha : Keep (s.rows.val[k]'(by rw [s.rows.property]; exact hk))
        ((Aeneas.Std.Array.set s.rows (UScalar.cast .Usize o) q).val[k]'(by
          rw [(Aeneas.Std.Array.set s.rows (UScalar.cast .Usize o) q).property]; exact hk)) := by
      simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
      split
      · rename_i he; subst he; exact hks.1
      · exact Keep.of
    exact Keep.trans ha (h4 k hk)

/-- Same order and count: a live row at a position is the row in one slot of
each table. -/
theorem live_pos_slot (sl sl' : slots.Slots (Pending S A) L) (hsl : SlotsOk sl)
    (hord : sl'.order = sl.order) (hcnt : sl'.count = sl.count) (i : Nat) (x : Pending S A)
    (hx : (live sl')[i]? = some x) :
    ∃ k, ∃ hk : k < L.val, (live sl)[i]? = some (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) ∧
      x = sl'.rows.val[k]'(by rw [sl'.rows.property]; exact hk) := by
  have hsl' : SlotsOk sl' := by
    obtain ⟨a, b, c⟩ := hsl; exact ⟨by rw [hcnt]; exact a, by rw [hord]; exact b, by rw [hord]; exact c⟩
  rw [live_getElem? _ hsl'] at hx
  split at hx
  · rename_i hi
    unfold rowAt at hx
    rw [hord] at hx
    cases ho : sl.order.val[i]? with
    | none => rw [ho] at hx; cases hx
    | some o =>
      rw [ho] at hx
      have hoL : o.val < L.val := hsl.2.2 o (List.mem_of_getElem? ho)
      refine ⟨o.val, hoL, ?_, ?_⟩
      · rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hcnt]; exact hi))]
        unfold rowAt; rw [ho]; exact List.getElem?_eq_getElem _
      · dsimp only at hx
        rw [List.getElem?_eq_getElem (by rw [sl'.rows.property]; exact hoL)] at hx
        exact (Option.some.inj hx).symm
  · cases hx

/-- A query's count on a server, split into those on connection `key` and the rest. -/
theorem countP_qTcp_split (s : Dns L S A C Q P X) (key hh : U64)
    (d : Dns.Endpoint) (xs : List Queued) :
    xs.countP (qTcpTo s hh d) = (xs.filter fun x => !usesKey key x).countP (qTcpTo s hh d) +
      (if srcOf s (.Tcp key) = some d then xs.countP (fun z => decide (onKey key z = some hh)) else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih, List.filter_cons]
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm =>
        simp [usesKey, qTcpTo, onKey]
      | Tcp k =>
        by_cases hk : k = key
        · subst hk
          simp only [usesKey, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hs : srcOf s (.Tcp k) = some d
          · simp only [hs, ↓reduceIte, List.countP_cons, onKey]
            by_cases hh' : h' = hh
            · subst hh'; simp [qTcpTo, hs]; omega
            · simp [qTcpTo, hh']
          · simp only [hs, ↓reduceIte, qTcpTo, decide_eq_true_eq, and_false, decide_false,
              Bool.false_eq_true, Nat.add_zero]
        · simp only [usesKey, hk, decide_false, Bool.not_false, ↓reduceIte, List.countP_cons]
          split
          · simp only [List.countP_cons, onKey, hk, ↓reduceIte, reduceCtorEq, decide_false,
              Bool.false_eq_true, Nat.add_zero]
            omega
          · simp only [onKey, hk, ↓reduceIte, reduceCtorEq, decide_false, Bool.false_eq_true,
              Nat.add_zero]
    | _ =>
      simp only [usesKey, Bool.not_false, ↓reduceIte, List.countP_cons, qTcpTo, onKey,
        Bool.false_eq_true, reduceCtorEq, decide_false]
      split <;> simp

/-- The connection's remote end, as `srcOf` names it. -/
theorem srcOf_remote (s : Dns L S A C Q P X) (key : U64) (remote : Endpoint)
    (h : reply.connection_remote s.connections s.connection_count key = ok (some remote)) :
    srcOf s (.Tcp key) = some (epOf remote) := by
  unfold srcOf; simp only [h, ofResult_ok]

theorem srcOf_remote_none (s : Dns L S A C Q P X) (key : U64)
    (h : reply.connection_remote s.connections s.connection_count key = ok none) :
    srcOf s (.Tcp key) = none := by
  unfold srcOf; simp only [h, ofResult_ok]

/-- What `release_unsent` leaves of the resolver, for `lose_connection`. -/
structure ReleaseLeft (s s1 : Dns L S A C Q P X) (key : U64) (xs : List Queued) : Prop where
  config : s1.config = s.config
  now : s1.now = s.now
  connections : s1.connections = s.connections
  connection_count : s1.connection_count = s.connection_count
  holds : QueueProofs.Holds s1.output xs
  order : s1.lookups.order = s.lookups.order
  count : s1.lookups.count = s.lookups.count
  rows : ∀ k (hk : k < L.val),
    SameRow (s.lookups.rows.val[k]'(by rw [s.lookups.rows.property]; exact hk))
      (s1.lookups.rows.val[k]'(by rw [s1.lookups.rows.property]; exact hk)) ∧
    ∀ {P' X' : Usize} (c : Config P' X') life,
      RowGood c life (s.lookups.rows.val[k]'(by rw [s.lookups.rows.property]; exact hk)) →
      RowGood c life (s1.lookups.rows.val[k]'(by rw [s1.lookups.rows.property]; exact hk))
  tcp : ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y →
    (live s1.lookups)[i]? = some x →
    ∀ j (hj : j < S.val), j < cntOf y.request →
      (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
        (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val -
          (if srcOf s (.Tcp key) = some (serverOf y.request j hj) then
            xs.countP (fun z => decide (onKey key z = some y.request.handle)) else 0)

/-- `lose_connection`: the queries still queued on the connection leave the
queue, and each gives its lookup back the TCP send it counted (board
decision, option (a)); the lookups' transmissions on it leave their rows;
the connection goes. -/
theorem lose_connection_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (key : U64) (hi : Inv cfg d s)
    (h : K m tr s) :
    Ok (Dns.lose_connection s key) (K m tr) := by
  intro s' h'
  match (DnsEffect.Lib.dns_lose_connection_effect s s' key).mp h' with
  | .run (s1 := s1) (i := i) (a := a) (q := q) (sl := sl) (release := hs1) (remove := hrem) (drop := hq) (lose := hsl) .. =>
    obtain ⟨xs, hxs⟩ := h.2
    have hok : RowsOk s.config s.lookups.rows := hi.config ▸ hi.rows
    have hA : s.config.work_limit.val ≤ A.val := hi.config ▸ hi.dims.2
    -- what the release leaves
    have hrel : ReleaseLeft s s1 key xs := by
      rcases DnsResolverInv.release_unsent_spec s key xs hxs s1 hs1 with ⟨hnone, hs1e⟩ |
        ⟨remote, sl1, q1, hrest⟩
      · subst s1
        refine {
          config := rfl, now := rfl, connections := rfl, connection_count := rfl,
          holds := hxs, order := rfl, count := rfl,
          rows := fun k hk => ⟨{
            request := rfl,
            current := rfl,
            server_next := rfl,
            udp_sends := rfl,
            remaining_le := Nat.le_refl _ },
            fun _ _ hg => hg⟩,
          tcp := fun i y x hy hx j hj hjc => ?_ }
        rw [hy] at hx; cases hx
        rw [srcOf_remote_none s key hnone]
        simp
      · obtain ⟨hrm, rfl, hq1, hus⟩ := hrest
        obtain ⟨o2, c2, hr2, ht2⟩ := unsends_live (cfg := s.config) key remote hA xs s.lookups sl1 hus
          h.1.slots hok h.1.handles h.1.servers
        refine {
          config := rfl, now := rfl, connections := rfl, connection_count := rfl,
          holds := hq1, order := o2, count := c2, rows := hr2,
          tcp := fun i y x hy hx j hj hjc => ?_ }
        have := ht2 i y x hy hx j hj hjc
        rw [srcOf_remote s key remote hrm]
        by_cases hep : epOf remote = serverOf y.request j hj
        · rw [iteT (by rw [hep])]; rw [iteT hep] at this; exact this
        · rw [iteF (fun hh => hep (Option.some.inj hh))]; rw [iteF hep] at this; exact this
    have hc1 := hrel.config; have hn1 := hrel.now; have hcs1 := hrel.connections
    have hcc1 := hrel.connection_count; have hxs1 := hrel.holds; have ho1 := hrel.order
    have hco1 := hrel.count; have hrows1 := hrel.rows; have htcp1 := hrel.tcp
    obtain ⟨a1, hl, rfl⟩ := (DnsEffect.Lookup.lose_all_effect s1.lookups sl key s1.now).mp hsl
    obtain ⟨hrs, hkeep⟩ := loseFrom_keep hl
    have hh' : QueueProofs.Holds q (xs.filter fun x => !usesKey key x) :=
      DnsEffect.Table.DropWalk.holds ((DnsEffect.Table.drop_where_effect _ _ _ _).mp hq) hxs1
        (fun x _ => uses_test key x)
    have hsl1 : SlotsOk s1.lookups := by
      obtain ⟨x1, x2, x3⟩ := h.1.slots
      exact ⟨by rw [hco1]; exact x1, by rw [ho1]; exact x2, by rw [ho1]; exact x3⟩
    set s2 : Dns L S A C Q P X :=
      { s1 with output := q, lookups := { s1.lookups with rows := a1 } }
      with hs2
    have ho : s2.lookups.order = s1.lookups.order := rfl
    have hc : s2.lookups.count = s1.lookups.count := rfl
    -- the rows of `s2` against those of `s`, slot by slot
    have hrowsS : RowsSame s.lookups.rows s2.lookups.rows := by
      intro k hk
      have _hs2 := (hrows1 k hk).1; have b0 := _hs2.request; have b1 := _hs2.current
      have b2 := _hs2.server_next; have b3 := _hs2.udp_sends; have b4 := _hs2.remaining_le
      have _hs1 := hrs k hk; have c0 := _hs1.request; have c1' := _hs1.current; have c2 := _hs1.server_next
      have c3 := _hs1.udp_sends; have c4 := _hs1.remaining_le
      exact {
        request := c0.trans b0,
        current := c1'.trans b1,
        server_next := c2.trans b2,
        udp_sends := c3.trans b3,
        remaining_le := Nat.le_trans c4 b4 }
    have hord2 : s2.lookups.order = s.lookups.order := ho.trans ho1
    have hcnt2 : s2.lookups.count = s.lookups.count := hc.trans hco1
    have hpos12 : ∀ (i : Nat) (x : Pending S A), (live s2.lookups)[i]? = some x →
        ∃ x1, (live s1.lookups)[i]? = some x1 ∧ Keep x1 x := by
      intro i x hx
      obtain ⟨k, hk, hx1, rfl⟩ := live_pos_slot s1.lookups s2.lookups hsl1 ho hc i x hx
      exact ⟨_, hx1, hkeep k hk⟩
    have hpos01 : ∀ (i : Nat) (x1 : Pending S A), (live s1.lookups)[i]? = some x1 →
        ∃ y, (live s.lookups)[i]? = some y ∧ SameRow y x1 ∧
          ∀ {P' X' : Usize} (c : Config P' X') life, RowGood c life y → RowGood c life x1 := by
      intro i x1 hx1
      obtain ⟨k, hk, hy, rfl⟩ := live_pos_slot s.lookups s1.lookups h.1.slots ho1 hco1 i x1 hx1
      exact ⟨_, hy, (hrows1 k hk).1, (hrows1 k hk).2⟩
    have hI2 : Inv2 m tr s2 := by
      refine Inv2.general h.1 hord2 hcnt2 hrowsS (by simp only [hs2]; exact hn1)
        (fun i y x hy hx hg => ?_) (fun ys hys => ⟨xs, {
        holds := hxs, queries := ?_, qsends := ?_, work := ?_, fails := ?_, tcp := ?_ }⟩)
        (by simp only [hs2]; exact hc1) ⟨by simp only [hs2]; exact hcs1, by simp only [hs2]; exact hcc1⟩
      · obtain ⟨x1, hx1, hk⟩ := hpos12 i x hx
        obtain ⟨y', hy', hs', hg'⟩ := hpos01 i x1 hx1
        rw [hy] at hy'; cases hy'
        have := RowGood.keep hk (hg' _ _ hg)
        exact this
      · intro y hy _
        rw [QueueProofs.holds_unique _ _ _ hys hh'] at hy
        exact (List.mem_filter.mp hy).1
      · intro hh d t
        rw [QueueProofs.holds_unique _ _ _ hys hh']
        exact qsends_drop_uses key hh d t xs
      · intro hh
        rw [QueueProofs.holds_unique _ _ _ hys hh']
        apply List.Sublist.countP_le
        exact List.filter_sublist
      · intro hh why hm
        rw [QueueProofs.holds_unique _ _ _ hys hh'] at hm
        exact (List.mem_filter.mp hm).1
      · intro i y x hy hx j hj hjc T hT
        rw [QueueProofs.holds_unique _ _ _ hys hh']
        obtain ⟨x1, hx1, hk⟩ := hpos12 i x hx
        have hb := htcp1 i y x1 hy hx1 j hj hjc
        rw [hk.tcp_sends]
        rw [countP_qTcp_split s key y.request.handle (serverOf y.request j hj) xs] at hT
        split at hT <;> rename_i hsp <;> simp only [hsp, ↓reduceIte] at hb <;> omega
    -- the connection goes
    have hcon := DnsResolverLog.remove_conns s2 key i a (by simp only [hs2]; rw [hcs1, hcc1] at hrem ⊢; exact hrem)
    have hkeys : (connsOf { s2 with connection_count := i, connections := a }).Pairwise
        (fun a b => a.key ≠ b.key) := by
      rw [hcon]; exact hI2.keysOk.filter _
    refine ⟨Inv2.conns hI2 i a hkeys (fun ys hys x hx hh r id qq o hxe dd hd => ?_), _, hh'⟩
    rw [QueueProofs.holds_unique _ _ _ hys hh'] at hx
    have hk' : usesKey key x = false := by simpa using (List.mem_filter.mp hx).2
    cases r with
    | Udp l rm => exact hd
    | Tcp k =>
      have hk : k ≠ key := by subst hxe; simpa [usesKey] using hk'
      by_cases hex : ∃ c' ∈ connsOf s2, c'.key = k
      · obtain ⟨c', hc', rfl⟩ := hex
        have hc'' : c' ∈ connsOf { s2 with connection_count := i, connections := a } := by
          rw [hcon]; exact List.mem_filter.mpr ⟨hc', by simpa using hk⟩
        rw [srcOf_conn _ hkeys c' hc'', ← srcOf_conn _ hI2.keysOk c' hc']
        exact hd
      · rw [srcOf_none _ k (fun c' hc' he => hex ⟨c', hc', he⟩)] at hd
        cases hd


end DnsResolverLog
