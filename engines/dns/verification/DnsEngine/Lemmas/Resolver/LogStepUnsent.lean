import DnsEngine.Lemmas.Resolver.LogStepBase
import DnsEngine.Lemmas.Resolver.ReleaseUnsent

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open DnsResolverInv DnsEngineCancel
open Classical

variable {L S A C Q P X : Usize}

/-- The general frame: the same slots, rows that keep what `Inv2` reads, the
same clock, and a queue whose queries were all queued before and whose UDP
queries are the same. -/
theorem Inv2.general {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hord : s'.lookups.order = s.lookups.order)
    (hcnt : s'.lookups.count = s.lookups.count) (hrows : RowsSame s.lookups.rows s'.lookups.rows)
    (hnow : s'.now = s.now)
    (hgood : ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s'.lookups)[i]? = some x →
      RowGood s.config (lifeOf tr y.request.handle) y → RowGood s.config (lifeOf tr y.request.handle) x)
    (hq : ∀ ys, QueueProofs.Holds s'.output ys → ∃ xs, QueueProofs.Holds s.output xs ∧
      (∀ y ∈ ys, isQuery y = true → y ∈ xs) ∧
      (∀ hh d t, ys.filterMap (qsendOf hh d t) = xs.filterMap (qsendOf hh d t)) ∧
      (∀ hh, ys.countP (qIs hh) ≤ xs.countP (qIs hh)) ∧
      (∀ hh why, Queued.Failed hh why ∈ ys → Queued.Failed hh why ∈ xs) ∧
      ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s'.lookups)[i]? = some x →
        ∀ j (hj : j < S.val), j < cntOf y.request → ∀ T,
          (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
            T + xs.countP (qTcpTo s y.request.handle (serverOf y.request j hj)) →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            T + ys.countP (qTcpTo s y.request.handle (serverOf y.request j hj)))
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
  have hto2 : ∀ x ∈ live s'.lookups, ∃ (i : Nat) (y : Pending S A), (live s.lookups)[i]? = some y ∧
      (live s'.lookups)[i]? = some x ∧ SameRow y x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, hy, hr⟩ := hpos i x hi
    exact ⟨i, y, hy, ⟨hi, hr⟩⟩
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
    obtain ⟨xs, hxs, hin, -⟩ := hq ys hys
    obtain ⟨y, hy, hyh, _hr24⟩ := h.queries xs hxs hh route id q opt (hin _ hm rfl)
    obtain ⟨hyq, hyr⟩ := _hr24
    obtain ⟨x, hx, hr⟩ := hfrom y hy
    refine ⟨x, hx, by rw [hr.request]; exact hyh, ⟨by rw [hyq]; unfold questionOf; rw [hr.request, hr.current], fun loc rem he => ?_⟩⟩
    obtain ⟨j, hj, hjc, hje⟩ := hyr loc rem he
    exact ⟨j, hj, by rw [hr.request]; exact hjc, by rw [hr.request]; exact hje⟩
  | backoff =>
    intro ys hys hh d
    obtain ⟨xs, hxs, _, _hr23⟩ := hq ys hys; obtain ⟨hf, -⟩ := _hr23
    have := h.backoff xs hxs hh d
    unfold recordOfServer at this ⊢
    rw [hnow, hf]; exact this
  | armed =>
    intro ys hys x hx j hj hjc t0 ht0
    obtain ⟨xs, hxs, _, _hr22⟩ := hq ys hys; obtain ⟨hf, -⟩ := _hr22
    obtain ⟨y, hy, hr⟩ := hto x hx
    unfold recordOfServer at ht0
    rw [hnow, hf, hr.request] at ht0
    rw [hr.request] at hjc
    have := h.armed xs hxs y hy j hj hjc t0 (by unfold recordOfServer; exact ht0)
    simp only [hr.server_next]; exact this
  | counted =>
    intro ys hys x hx j hj hjc
    obtain ⟨xs, hxs, _, _hr27⟩ := hq ys hys; obtain ⟨hf, -⟩ := _hr27
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.request]; exact hjc
    have := h.counted xs hxs y hy j hj hjc'
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.request]
    simp only [hr.udp_sends]
    exact this
  | strays =>
    intro ys hys x hx d hd
    obtain ⟨xs, hxs, _, _hr26⟩ := hq ys hys; obtain ⟨hf, -⟩ := _hr26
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
    obtain ⟨xs, hxs, _, _hr25⟩ := hq ys hys; obtain ⟨hf, -⟩ := _hr25
    have := h.capped xs hxs hh d (fun y hy => by
      obtain ⟨x, hx, hr⟩ := hfrom y hy
      rw [← hr.request]; exact hnl x hx)
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hcfg]
    exact this
  | worked =>
    intro ys hys x hx
    obtain ⟨xs, hxs, _, _hr29⟩ := hq ys hys; obtain ⟨-, hc, -⟩ := _hr29
    obtain ⟨y, hy, hr⟩ := hto x hx
    have := h.worked xs hxs y hy
    have := hc y.request.handle
    have := hr.remaining_le
    rw [hcfg, hr.request]
    unfold workOf at *
    omega
  | workCap =>
    intro ys hys hh hnl
    obtain ⟨xs, hxs, _, _hr28⟩ := hq ys hys; obtain ⟨-, hc, -⟩ := _hr28
    have := h.workCap xs hxs hh (fun y hy => by
      obtain ⟨x, hx, hr⟩ := hfrom y hy
      rw [← hr.request]; exact hnl x hx)
    have := hc hh
    rw [hcfg]
    unfold workOf at *
    omega
  | rowsGood =>
    intro x hx
    obtain ⟨i, y, hy, _hr34⟩ := hto2 x hx; obtain ⟨hx', hr⟩ := _hr34
    rw [hcfg, hr.request]
    exact hgood i y x hy hx' (h.rowsGood y (List.mem_of_getElem? hy))
  | countedGe =>
    intro ys hys x hx j hj hjc
    obtain ⟨xs, hxs, _, _hr33⟩ := hq ys hys; obtain ⟨hf, -⟩ := _hr33
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.request]; exact hjc
    have := h.countedGe xs hxs y hy j hj hjc'
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.request]
    simp only [hr.udp_sends]
    exact this
  | optOk =>
    intro ys hys x hx hreq
    obtain ⟨xs, hxs, hin, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.request] at hreq ⊢
    obtain ⟨h1, h2⟩ := h.optOk xs hxs y hy hreq
    exact ⟨h1, fun r id q opt hm => h2 r id q opt (hin _ hm rfl)⟩
  | fails =>
    intro ys hys hh why hm
    obtain ⟨xs, hxs, _, _hr32⟩ := hq ys hys; obtain ⟨-, -, hfl, -⟩ := _hr32
    rw [hcfg, hnow]; exact h.fails xs hxs hh why (hfl hh why hm)
  | tcpGe =>
    intro ys hys x hx j hj hjc
    obtain ⟨xs, hxs, _, _hr31⟩ := hq ys hys; obtain ⟨-, -, -, htc⟩ := _hr31
    obtain ⟨i, y, hy, _hr30⟩ := hto2 x hx; obtain ⟨hx', hr⟩ := _hr30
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

theorem lose_all_loop_same (key now : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (at_ : Usize),
      Ok (lookup.lose_all_loop sl key now at_) (fun r => RowsSame sl.rows r.1 ∧
        r.2.1 = sl.order ∧ r.2.2 = sl.count) := by
  apply lookup.lose_all_loop.fixpoint_induct key now
    (motive := fun f => ∀ (sl : slots.Slots (Pending S A) L) at_, Ok (f sl at_)
      (fun r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count))
  · exact Ok.admissible2 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize)
      (fun sl _ r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count)
  · intro f ih sl at_ r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨a, ha, at1, _hr21⟩ := h; obtain ⟨-, h⟩ := _hr21
      obtain ⟨h1, h2, h3⟩ := ih _ at1 r h
      have hsa : RowsSame sl.rows a := by
        split at ha
        · ok_simp ha
          obtain ⟨i, _, slot, _hr20⟩ := ha; obtain ⟨-, ha⟩ := _hr20
          split at ha
          · ok_simp ha
            obtain ⟨p, back, hmut, _hr19⟩ := ha; obtain ⟨p1, hp1, rfl⟩ := _hr19
            obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
            apply RowsSame.set _ _ hsl
            unfold lookup.lose at hp1
            ok_simp hp1
            obtain ⟨b, -, hp1⟩ := hp1
            split at hp1
            · ok_simp hp1; obtain ⟨i, a, -, rfl⟩ := hp1; exact {
              request := rfl,
              current := rfl,
              server_next := rfl,
              udp_sends := rfl,
              remaining_le := Nat.le_refl _ }
            · rw [ok_eq_ok] at hp1; subst hp1; exact {
              request := rfl,
              current := rfl,
              server_next := rfl,
              udp_sends := rfl,
              remaining_le := Nat.le_refl _ }
          · rw [ok_eq_ok] at ha; subst ha; exact RowsSame.refl _
        · rw [ok_eq_ok] at ha; subst ha; exact RowsSame.refl _
      exact ⟨hsa.trans h1, h2, h3⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨RowsSame.refl _, rfl, rfl⟩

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
    unfold Dns.unsend at ht
    ok_simp ht
    obtain ⟨at_, hat, ht⟩ := ht
    unfold slots.Slots.find slots.Slots.find_from at hat
    obtain ⟨-, hr2, hr3, hr4⟩ := DnsEngineCancel.find_from_loop_handle t.lookups hh hsl.1
      t.lookups.count.val 0#usize (by simp) at_ hat
    split at ht
    · rename_i hlt
      ok_simp ht
      obtain ⟨slot, hslot, ht⟩ := ht
      split at ht
      · ok_simp ht
        obtain ⟨p, hp, sv, _hr15⟩ := ht; obtain ⟨hsv, p1, back, _hr16⟩ := _hr15
        obtain ⟨hmut, p2, hp2, rfl⟩ := _hr16
        obtain ⟨hsL, rfl, rfl⟩ := DnsResolverInv.rows_index_mut _ _ _ _ hmut
        obtain ⟨hsL', rfl⟩ := DnsResolverInv.rows_index _ _ _ hp
        obtain ⟨o, ho, hso, _hr14⟩ := rowAt_slot _ _ hsl at_ slot (by scalar_tac) hslot
        obtain ⟨-, hrowAt⟩ := _hr14
        have hpl : (live t.lookups)[at_.val]? = some
            (t.lookups.rows.val[slot.val]'(by rw [t.lookups.rows.property]; exact hsL)) := by
          rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac)), hrowAt,
            List.getElem?_eq_getElem]
        obtain ⟨p0, hp0, hp0h⟩ := hr4 (by scalar_tac)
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
      · rename_i hge
        exfalso
        obtain ⟨o, _, _, _hr13⟩ := rowAt_slot _ _ hsl at_ slot (by scalar_tac) hslot
        obtain ⟨hsL, -⟩ := _hr13
        exact hge (by scalar_tac)
    · rename_i hge
      rw [ok_eq_ok] at ht; subst ht
      refine ⟨rfl, rfl, fun k hk => Or.inl rfl, fun i y hy => ⟨y, hy, fun he => ?_, fun _ => rfl⟩⟩
      exfalso
      rw [hk, Option.some.injEq] at he
      rw [live_getElem? _ hsl] at hy
      split at hy
      · rename_i hic
        exact hr3 i (by simp) (by scalar_tac) y hy he.symm
      · cases hy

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
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, hrem, rfl⟩ := h
    refine ⟨Keep.of (h7 := fun x hx => ?_), {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }⟩
    unfold table.remove at hrem
    exact remove_loop_sub _ key p.attempts p.attempt_count p.attempt_count.val p.attempts 0#usize 0#usize
      (by simp) (le_refl _) (fun _ _ _ => rfl) (fun x hx => by simp at hx) _ hrem x hx
  · rw [ok_eq_ok] at h; subst h
    exact ⟨Keep.of, {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }⟩

theorem lose_all_loop_keep (key now : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (at_ : Usize),
      Ok (lookup.lose_all_loop sl key now at_) (fun r => RowsSame sl.rows r.1 ∧
        r.2.1 = sl.order ∧ r.2.2 = sl.count ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (r.1.val[k]'(by rw [r.1.property]; exact hk))) := by
  apply lookup.lose_all_loop.fixpoint_induct key now
    (motive := fun f => ∀ (sl : slots.Slots (Pending S A) L) at_, Ok (f sl at_)
      (fun r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (r.1.val[k]'(by rw [r.1.property]; exact hk))))
  · exact Ok.admissible2 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize)
      (fun sl _ r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (r.1.val[k]'(by rw [r.1.property]; exact hk)))
  · intro f ih sl at_ r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨a, ha, at1, _hr10⟩ := h; obtain ⟨-, h⟩ := _hr10
      obtain ⟨h1, h2, h3, h4⟩ := ih _ at1 r h
      have hsa : RowsSame sl.rows a ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (a.val[k]'(by rw [a.property]; exact hk)) := by
        split at ha
        · ok_simp ha
          obtain ⟨i, _, slot, _hr9⟩ := ha; obtain ⟨-, ha⟩ := _hr9
          split at ha
          · ok_simp ha
            obtain ⟨p, back, hmut, _hr8⟩ := ha; obtain ⟨p1, hp1, rfl⟩ := _hr8
            obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
            obtain ⟨hk1, hs1⟩ := lose_keep _ p1 key now hp1
            refine ⟨RowsSame.set _ _ hsl _ hs1, fun k hk => ?_⟩
            simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
            split
            · rename_i he; subst he; exact hk1
            · exact Keep.of
          · rw [ok_eq_ok] at ha; subst ha; exact ⟨RowsSame.refl _, fun k hk => Keep.of⟩
        · rw [ok_eq_ok] at ha; subst ha; exact ⟨RowsSame.refl _, fun k hk => Keep.of⟩
      refine ⟨hsa.1.trans h1, h2, h3, fun k hk => ?_⟩
      have _hs7 := hsa.2 k hk; have a0 := _hs7.request; have a1 := _hs7.removed
      have a2 := _hs7.preferred; have a3 := _hs7.tcp; have a4 := _hs7.tcp_sends
      have a5 := _hs7.udp_sends; have a6 := _hs7.edns; have a7 := _hs7.attempts_sub
      have _hs6 := h4 k hk; have b0 := _hs6.request; have b1 := _hs6.removed; have b2 := _hs6.preferred
      have b3 := _hs6.tcp; have b4 := _hs6.tcp_sends; have b5 := _hs6.udp_sends; have b6 := _hs6.edns
      have b7 := _hs6.attempts_sub
      exact {
        request := b0.trans a0,
        removed := b1.trans a1,
        preferred := b2.trans a2,
        tcp := b3.trans a3,
        tcp_sends := b4.trans a4,
        udp_sends := b5.trans a5,
        edns := b6.trans a6,
        attempts_sub := (fun x hx => a7 x (b7 x hx)) }
    · rw [ok_eq_ok] at h; subst h; exact ⟨RowsSame.refl _, rfl, rfl, fun k hk => Keep.of⟩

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

/-- `lose_connection`: the queries still queued on the connection leave the
queue, and each gives its lookup back the TCP send it counted (board
decision, option (a)); the lookups' transmissions on it leave their rows;
the connection goes. -/
theorem lose_connection_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (key : U64) (hi : Inv cfg d s)
    (h : K m tr s) :
    Ok (Dns.lose_connection s key) (K m tr) := by
  intro s' h'
  unfold Dns.lose_connection at h'
  ok_simp h'
  obtain ⟨s1, hs1, i, _hr4⟩ := h'; obtain ⟨a, hrem, q, _hr5⟩ := _hr4; obtain ⟨hq, sl, hsl, rfl⟩ := _hr5
  obtain ⟨xs, hxs⟩ := h.2
  have hok : RowsOk s.config s.lookups.rows := hi.config ▸ hi.rows
  have hA : s.config.work_limit.val ≤ A.val := hi.config ▸ hi.dims.2
  -- what the release leaves
  obtain ⟨hc1, hn1, hcs1, ⟨hcc1, hxs1, ho1, ⟨hco1, hrows1, htcp1⟩⟩⟩ :
      s1.config = s.config ∧ s1.now = s.now ∧ s1.connections = s.connections ∧
      s1.connection_count = s.connection_count ∧ QueueProofs.Holds s1.output xs ∧
      s1.lookups.order = s.lookups.order ∧ s1.lookups.count = s.lookups.count ∧
      (∀ k (hk : k < L.val), SameRow (s.lookups.rows.val[k]'(by rw [s.lookups.rows.property]; exact hk))
        (s1.lookups.rows.val[k]'(by rw [s1.lookups.rows.property]; exact hk)) ∧
        ∀ {P' X' : Usize} (c : Config P' X') life,
          RowGood c life (s.lookups.rows.val[k]'(by rw [s.lookups.rows.property]; exact hk)) →
          RowGood c life (s1.lookups.rows.val[k]'(by rw [s1.lookups.rows.property]; exact hk))) ∧
      ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s1.lookups)[i]? = some x →
        ∀ j (hj : j < S.val), j < cntOf y.request →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val -
              (if srcOf s (.Tcp key) = some (serverOf y.request j hj) then
                xs.countP (fun z => decide (onKey key z = some y.request.handle)) else 0) := by
    rcases DnsResolverInv.release_unsent_spec s key xs hxs s1 hs1 with ⟨hnone, hs1e⟩ |
      ⟨remote, sl1, q1, ⟨hrm, rfl, hq1, hus⟩⟩
    · subst s1
      refine ⟨rfl, rfl, rfl, ⟨rfl, hxs, rfl, ⟨rfl, fun k hk => ⟨{
        request := rfl,
        current := rfl,
        server_next := rfl,
        udp_sends := rfl,
        remaining_le := Nat.le_refl _ },
        fun _ _ hg => hg⟩, fun i y x hy hx j hj hjc => ?_⟩⟩⟩
      rw [hy] at hx; cases hx
      rw [srcOf_remote_none s key hnone]
      simp
    · obtain ⟨o2, c2, hr2, ht2⟩ := unsends_live (cfg := s.config) key remote hA xs s.lookups sl1 hus
        h.1.slots hok h.1.handles h.1.servers
      refine ⟨rfl, rfl, rfl, ⟨rfl, hq1, o2, ⟨c2, hr2, fun i y x hy hx j hj hjc => ?_⟩⟩⟩
      have := ht2 i y x hy hx j hj hjc
      rw [srcOf_remote s key remote hrm]
      by_cases hep : epOf remote = serverOf y.request j hj
      · rw [iteT (by rw [hep])]; rw [iteT hep] at this; exact this
      · rw [iteF (fun hh => hep (Option.some.inj hh))]; rw [iteF hep] at this; exact this
  unfold lookup.lose_all at hsl
  ok_simp hsl
  obtain ⟨a1, a2, i1, _hr3⟩ := hsl; obtain ⟨hl, rfl⟩ := _hr3
  obtain ⟨hrs, ho, hc, hkeep⟩ := lose_all_loop_keep key s1.now s1.lookups 0#usize _ hl
  obtain ⟨q', hq', hh'⟩ := DnsEngineCancel.drop_where_spec
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key (usesKey key) (uses_test key)
    s1.output xs hxs1
  rw [hq, ok_eq_ok] at hq'
  subst hq'
  have hsl1 : SlotsOk s1.lookups := by
    obtain ⟨x1, x2, x3⟩ := h.1.slots
    exact ⟨by rw [hco1]; exact x1, by rw [ho1]; exact x2, by rw [ho1]; exact x3⟩
  set s2 : Dns L S A C Q P X := Dns.mk s1.now s1.connection_count s1.opening_count s1.client_credits
    s1.draw s1.server_idle q s1.config ⟨a1, a2, i1⟩ s1.rtts s1.connections s1.opening with hs2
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
      (fun i y x hy hx hg => ?_) (fun ys hys => ⟨xs, hxs, ?_, ⟨?_, ?_, ?_, ?_⟩⟩)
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
