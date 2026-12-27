import DnsEngine.Lemmas.Resolver.LogTickHelpers
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Tick.Send
import DnsEngine.Effect.Lookup.Record
import DnsEngine.Effect.Tick.StartOpen
import DnsEngine.Effect.Dns.Room
import DnsEngine.Effect.Lookup.IsNext
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.Lookup.FirstNext
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Tick.UdpWait
import DnsEngine.Effect.Tick.SourceFor
import DnsEngine.Effect.Tick.OpenChoice
import DnsEngine.Effect.Tick.ServiceUdp
import DnsEngine.Effect.Tick.ServiceTcp
import DnsEngine.Effect.Tick.ServiceOne
import DnsEngine.Effect.Tick.Service
import DnsEngine.Effect.Wake.Outstanding
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Tick.CloseIdle
import DnsEngine.Effect.Tick.Tick
import DnsEngine.Effect.Table.Any
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Config.UdpDelay
import DnsEngine.Effect.Lookup.ArmServer
import DnsEngine.Effect.Lookup.Ready
import DnsEngine.Effect.Tick.Fits
import DnsEngine.Effect.Tick.RouteDelay
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Effect.Tick.UdpSource
import DnsEngine.Effect.Tick.TcpRoute
import DnsEngine.Effect.Tick.TcpConnection
import DnsEngine.Effect.Table.ClientTo
import DnsEngine.Effect.Table.Uses
import DnsEngine.Effect.Queue.Push

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel


variable {L S A C Q P X : Usize}

theorem enqueue_qholds (s : Dns L S A C Q P X) (x : Queued)
    (h : QHolds s) : Ok (Dns.enqueue s x) QHolds := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h
  obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect s s' x).mp h'
  obtain ⟨po⟩ := DnsEffect.Queue.push_named s.output xs hxs x
  match po with
  | { r := b, q' := q3, run := hpush', pushed := hcase } =>
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  cases hcase with
  | stored _ _ h3 =>
    exact ⟨_, h3⟩
  | full _ _ h3 =>
    subst h3; exact ⟨_, hxs⟩

theorem send_qholds (s : Dns L S A C Q P X) (slot srv : Usize)
    (route : Route) (draw : Draw) (delay : U64) (all_in : Bool) (h : QHolds s) :
    Ok (tick.Dns.send s slot srv route draw delay all_in) QHolds := by
  intro s' h'
  match (DnsEffect.Tick.send_effect s s' slot srv route draw delay all_in).mp h' with
  | .outside .. => exact h
  | .sent (s1 := s1) (touch := touch) (enqueue := enqueue) .. =>
    have e2 := (touch_frame _ route s1 touch).output
    refine enqueue_qholds _ _ ?_ s' enqueue
    show ∃ xs, QueueProofs.Holds s1.output xs
    rw [e2]; exact h

theorem QNext.of_noq {s : Dns L S A C Q P X} (hn : NoQ s) : QNext s := by
  intro xs hxs p _ hex
  obtain ⟨x, hm, hqx⟩ := hex
  have := hn xs hxs _ hm
  rw [isQuery_of_qIs hqx] at this
  cases this

theorem record_next (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    p'.next.val = attempt.sent.val + delay.val := by
  match (DnsEffect.Lookup.record_effect p p' server attempt delay retry all_in).mp h with
  | .mk (n := n) (due := due) (arm := arm) .. =>
    rw [DnsEffect.Lookup.arm_server_eq, ok.injEq] at arm
    subst arm
    rw [show ∀ q : Pending S A, (DnsEffect.Lookup.armed q server).next = q.next from
      fun q => DnsEffect.Lookup.armed_frame q server .next (by decide)]
    dsimp only
    have := UScalar.add_equiv attempt.sent delay
    rw [due] at this; simp at this; omega

/-- A row set in place at position `at_` of a list with distinct handles: a
member is the new row, or an old one with another handle. -/
theorem mem_set_other (l : List (Pending S A))
    (hd : l.Pairwise (fun a b => a.request.handle ≠ b.request.handle)) (at_ : Nat) (p v : Pending S A)
    (hpl : l[at_]? = some p) (y : Pending S A) (hy : y ∈ l.set at_ v) :
    y = v ∨ (y ∈ l ∧ y.request.handle ≠ p.request.handle) := by
  have hat' : at_ < l.length := (List.getElem?_eq_some_iff.mp hpl).1
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
  by_cases hka : k = at_
  · subst hka; left; rw [← hky]; simp
  · right
    have hk' : k < l.length := by simpa using hk
    have hyk : y = l[k] := by
      rw [← hky, List.getElem_set]; simp [Ne.symm hka]
    refine ⟨hyk ▸ List.getElem_mem hk', ?_⟩
    rw [hyk]
    have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) hd hat' hk' hka
    have hp' : l[at_] = p := Option.some.inj ((List.getElem?_eq_getElem hat').symm.trans hpl)
    rw [hp'] at this
    exact this

/-- `send` keeps `QNext`: the lookup it sends for waits for at least `delay`. -/
theorem send_qnext {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot srv : Usize) (route : Route) (draw : Draw) (delay : U64)
    (all_in : Bool) (hi2 : Inv2 m tr s) (hQ : QHolds s) (hq : QNext s) (hp : LivePos s at_ slot)
    (hdel : 0 < delay.val) :
    Ok (tick.Dns.send s slot srv route draw delay all_in) QNext := by
  intro s' h'
  match (DnsEffect.Tick.send_effect s s' slot srv route draw delay all_in).mp h' with
  | .outside .. => exact hq
  | .sent (row := p0) (row' := p2) (row1 := p3) (att := att) (cred := cred) (s1 := s1)
      (q := question) (cased := cased) (read := hp0) (attempt := attempt) (record := hrec)
      (touch := htouch) (reread := hp3) (enqueue := enqueue) .. =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
    have hsa := rowAt_slot _ _ hi2.slots at_ slot hp.1 hp.2
    obtain ⟨o, ho, hso⟩ := hsa.order
    have hrowAt := hsa.row
    have hpl : (live s.lookups)[at_.val]? = some p := by
      rw [live_getElem? _ hi2.slots, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
        List.getElem?_eq_getElem]
    have hreq : p2.request = p.request :=
      ((DnsEffect.Lookup.record_effect _ _ _ _ _ _ _).mp hrec).same .request (by decide)
    have hnx := record_next p p2 srv _ delay _ _ hrec
    have _hs32 := touch_frame _ route s1 htouch; have e1 := _hs32.lookups; have e2 := _hs32.output
    have e3 := _hs32.now
    simp only at e1 e2 e3
    have hrows1 : s1.lookups.rows = s.lookups.rows.set slot p2 := by
      simp only [e1, DnsResolverRecord.withRow]
    have hp3' : p3 = p2 := by
      rw [hrows1] at hp3
      rw [DnsEngineTakeReplyRetry.index_set _ slot p2 hsL, ok_eq_ok] at hp3
      exact hp3.symm
    subst hp3'
    have hlive' : live s1.lookups = (live s.lookups).set at_.val p3 := by
      rw [e1]
      have := set_live s.lookups hi2.slots slot p3 at_.val o ho hso
      simp only [hp.1, ↓reduceIte] at this
      exact this
    obtain ⟨xs, hxs⟩ := hQ
    have hxs1 : QueueProofs.Holds s1.output xs := by rw [e2]; exact hxs
    obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp enqueue
    obtain ⟨po⟩ := DnsEffect.Queue.push_named s1.output xs hxs1
      (Queued.Query p3.request.handle route draw.id { question with «name» := cased }
        (DnsEffect.Tick.sendOpt p))
    match po with
    | { r := b, q' := q3, run := hpush', pushed := hcase } =>
    rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
    obtain ⟨-, rfl⟩ := hpush'
    intro ys hys y hy hm
    simp only at hy hys ⊢
    rw [e3]
    rw [hlive'] at hy
    rcases mem_set_other _ hi2.handles at_.val p p3 hpl y hy with rfl | ⟨hy, hne⟩
    · have hs := attempt.sentAt
      rw [hs] at hnx
      dsimp only [DnsResolverRecord.withRow]
      omega
    · have hys' : ∃ x ∈ xs, qIs y.request.handle x = true := by
        obtain ⟨x, hm', hqx⟩ := hm
        cases hcase with
        | stored _ _ h3 =>
          rw [QueueProofs.holds_unique _ _ _ hys h3] at hm'
          rcases List.mem_append.mp hm' with hm' | hm'
          · exact ⟨x, hm', hqx⟩
          · simp only [List.mem_singleton] at hm'
            subst hm'
            simp only [qIs, decide_eq_true_eq] at hqx
            exact absurd (hqx.symm.trans (by rw [hreq])) hne
        | full _ _ h3 =>
          subst h3
          rw [QueueProofs.holds_unique _ _ _ hys hxs1] at hm'
          exact ⟨x, hm', hqx⟩
      exact hq xs hxs y hy hys'

theorem start_open_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (loc remote : Endpoint) (h : K m tr s)
    (hq : QNext s) (hp : LivePos s at_ slot) :
    Ok (tick.Dns.start_open s slot loc remote) (fun s' => K m tr s' ∧ QNext s') := by
  intro s' h'
  match (DnsEffect.Tick.start_open_effect s s' slot loc remote).mp h' with
  | .opened (rem := rem) (cost := cost) (enqueue := enqueue) .. | .full (rem := rem) (cost := cost)
      (enqueue := enqueue) .. =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ cost.read
    refine ⟨K.enqueue_nf _ _ rfl rfl ?_ s' enqueue, QNext.enqueue _ _ rfl ?_ ?_ s' enqueue⟩
    · exact h.write at_ slot hp hsL
        { s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL) with
          remaining := rem } {
        request := rfl,
        current := rfl,
        server_next := rfl,
        udp_sends := rfl,
        remaining_le := (by have := DnsResolverInv.u32_pred cost.take; simp only; omega) }
        rfl rfl rfl
    · exact QNext.write hq h.inv.slots at_ slot hp hsL _ rfl rfl rfl rfl id
    · exact h.holds

/-- `Dns::room`: the queue has a place. -/
theorem room_lt (s : Dns L S A C Q P X) (h : Dns.room s = ok true) :
    s.output.len.val < Q.val := by
  have := DnsEffect.Lib.room_true h
  unfold DnsEffect.Lib.roomFor at this
  omega

/-- A server `is_next` gives is not removed. -/
theorem is_next_not_removed (p : Pending S A) (j : Usize) (retry : U32) (all_in : Bool)
    (h : lookup.is_next p j retry all_in = ok true) : ¬ RemovedBit p j.val := by
  rw [DnsEffect.Lookup.is_next_eq, ok.injEq] at h
  intro hb
  have hr : DnsEffect.Lookup.removedBit p j.val = true := decide_eq_true hb
  simp [DnsEffect.Lookup.isNextAt, DnsEffect.Lookup.eligibleAt, hr] at h

/-- A server that is not removed can be reached: some source fits it. -/
theorem fits_of_not_removed {cfg : Config P X} {life : List (LEv S)}
    (p : Pending S A) (hg : RowGood cfg life p) (j : Nat) (hj : j < S.val) (hjc : j < cntOf p.request)
    (hr : ¬ RemovedBit p j) :
    ∃ k, ∃ hk : k < P.val, k < cfg.source_count.val ∧
      tick.fits (cfg.sources.val[k]'(by rw [cfg.sources.property]; exact hk))
        (p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj))
        (p.request.sources.val[j]'(by rw [p.request.sources.property]; exact hj)) = ok true := by
  by_contra hno
  exact hr (hg.unreach j hj hjc (fun k hk hkc hf => hno ⟨k, hk, hkc, hf⟩))

/-- The server `first_next` names is next in turn. -/
theorem first_next_is_next (p : Pending S A) (retry : U32) (all_in : Bool) (first : Usize)
    (hfirst : lookup.first_next p retry all_in = ok first) (hlt : first.val < cntOf p.request) :
    lookup.is_next p first retry all_in = ok true ∧ first.val < S.val := by
  have hfv := (DnsEffect.Lookup.first_next_effect p retry all_in first).mp hfirst
  have hsc : (DnsEffect.Lookup.serverCount p.request).val = cntOf p.request := by
    rw [DnsEffect.Lookup.serverCount_val]; rfl
  refine ⟨?_, by unfold cntOf at hlt; omega⟩
  rw [DnsEffect.Lookup.is_next_eq, hfv, DnsEffect.Lookup.firstNext_isNext p retry all_in (by omega)]

/-- A server `j` ahead of the fold at `i`, below `n`, that is `good`. -/
structure AheadGood (i n : Usize) (good : Nat → Prop) (j : Nat) : Prop where
  from_i : i.val ≤ j
  below : j < n.val
  holds : good j

/-- A fold of `udp_wait` steps that holds a time, or has ahead a server whose
step gives one, answers a time. -/
theorem udp_wait_fold_some {row : Pending S A} {c : Config P X} {all_in : Bool} {n : Usize}
    (good : Nat → Prop)
    (hgood : ∀ (j : Usize) acc acc', good j.val →
      DnsEffect.Tick.UdpWaitStep row c all_in j acc acc' → acc'.isSome)
    {i : Usize} {acc r : Option U64}
    (fold : Loop.LoopFold n (DnsEffect.Tick.UdpWaitStep row c all_in) i acc r)
    (h : acc.isSome ∨ ∃ j, AheadGood i n good j) : r.isSome := by
  match fold with
  | .done (past := past) =>
    rcases h with h | ⟨j, hj⟩
    · exact h
    · have := hj.from_i; have := hj.below; omega
  | .step (i1 := i1) (acc' := acc') (st := st) (inc := inc) (rest := rest) .. =>
    apply udp_wait_fold_some good hgood rest
    have hi1 : i1.val = i.val + 1 := DnsResolverInv.usize_succ inc
    rcases h with h | ⟨j, hj⟩
    · left
      match st with
      | .far .. => exact h
      | .notNext .. => exact h
      | .noSource .. => exact h
      | .due .. => rfl
    · by_cases hji : j = i.val
      · subst hji
        exact Or.inl (hgood i acc acc' hj.holds st)
      · have := hj.from_i
        exact Or.inr ⟨j, { from_i := by omega, below := hj.below, holds := hj.holds }⟩

/-- RFC 1035 7.2: a due lookup with a next server: `udp_wait` gives a time. -/
theorem udp_wait_some {life : List (LEv S)} (cfg : Config P X) (p : Pending S A)
    (hg : RowGood cfg life p) (all_in : Bool) (first : Usize)
    (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first) (hlt : first.val < cntOf p.request)
    (w : Option U64) (hw : tick.udp_wait p cfg all_in = ok w) : w.isSome := by
  obtain ⟨hnext, hfS⟩ := first_next_is_next p _ all_in first hfirst hlt
  obtain ⟨k, hk, hkc, hfit⟩ := fits_of_not_removed p hg first.val hfS (by omega)
    (is_next_not_removed p first _ _ hnext)
  match (DnsEffect.Tick.udp_wait_effect p cfg all_in w).mp hw with
  | .run (n := n) (count := count) (steps := steps) .. =>
  rw [DnsEffect.Lookup.server_count_eq, ok.injEq] at count
  subst count
  have hsc : (DnsEffect.Lookup.serverCount p.request).val = cntOf p.request := by
    rw [DnsEffect.Lookup.serverCount_val]; rfl
  refine udp_wait_fold_some (fun j => j = first.val) (fun j acc acc' hj st => ?_) steps
    (Or.inr ⟨first.val, { from_i := by simp, below := by omega, holds := rfl }⟩)
  have hjf : j = first := UScalar.eq_of_val_eq hj
  subst hjf
  match st with
  | .far (past := past) .. => exact absurd hfS past
  | .notNext (next := next) .. => rw [hnext] at next; simp at next
  | .noSource (toward := toward) (source := source) (none := hno) .. =>
    exfalso
    rw [DnsEffect.Table.index_live _ _ hfS, ok.injEq] at toward
    subst toward
    match (DnsEffect.Tick.source_for_effect cfg _ _).mp source with
    | .found (below := below) .. => exact hno below
    | .none (all := all) =>
      obtain ⟨kk, hkk⟩ : ∃ kk : Usize, kk.val = k :=
        ⟨UScalar.ofNatCore k (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
      subst hkk
      cases all kk hkc with
      | far past => exact past hk
      | other read family =>
        rw [DnsEffect.Table.index_live _ _ hk, ok.injEq] at read
        subst read
        exact family ((DnsEffect.Tick.fits_effect _ _ _ true).mp hfit).wide
  | .due .. => rfl

/-- RFC 7766 6.2.1: a due TCP lookup with a next server has an open to wait
for or a source to open one from. -/
theorem open_choice_some {life : List (LEv S)} (cfg : Config P X)
    (p : Pending S A) (hg : RowGood cfg life p) (opening : Array Open C) (oc : Usize) (all_in : Bool)
    (first : Usize) (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first)
    (hlt : first.val < cntOf p.request) (r : tick.OpenChoice)
    (hr : tick.open_choice p cfg opening oc all_in = ok r) : r ≠ tick.OpenChoice.Nothing := by
  obtain ⟨hnext, hfS⟩ := first_next_is_next p _ all_in first hfirst hlt
  have hnr := is_next_not_removed p first _ _ hnext
  have hsc : (DnsEffect.Lookup.serverCount p.request).val = cntOf p.request := by
    rw [DnsEffect.Lookup.serverCount_val]; rfl
  intro hr0
  subst hr0
  match (DnsEffect.Tick.open_choice_effect p cfg opening oc all_in _).mp hr with
  | .nothing (n := n) (count := count) (all := all) =>
    rw [DnsEffect.Lookup.server_count_eq, ok.injEq] at count
    subst count
    match all first (by omega) with
    | .far (past := past) => exact past hfS
    | .notNext (next := next) => rw [hnext] at next; simp at next
    | .unreachable (remote := remote) (wanted := wanted) (src := v) (toward := toward)
        (want := want) (source := source) (none := hno) .. =>
      rw [DnsEffect.Table.index_live _ _ hfS, ok.injEq] at toward want
      subst toward
      subst want
      obtain ⟨h1, h2⟩ := source_to_spec cfg p.request first.val hfS v source
      have hlt' : v.val < cfg.source_count.val := by
        by_contra hge
        exact hnr (hg.unreach first.val hfS (by omega) (h2.mp (by omega)))
      exact hno ⟨(h1 hlt').1, hlt'⟩

theorem service_udp_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (at_ slot : Usize)
    (all_in : Bool) (hi : Inv cfg d s) (h : K m tr s) (hq : QNext s) (hm : m ≤ cfg.udp_minimum.val)
    (hm0 : 0 < m) (hL : L.val < 2 ^ 16) (hp : LivePos s at_ slot)
    (htcp : ∀ p, Array.index_usize s.lookups.rows slot = ok p → p.tcp = false)
    (hroom : s.output.len.val < Q.val)
    (hwait : ∀ p, Array.index_usize s.lookups.rows slot = ok p → ∀ w,
      tick.udp_wait p s.config all_in = ok w → w.isSome) :
    Ok (tick.Dns.service_udp s at_ slot all_in) (fun r => K m tr r.2 ∧ QNext r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.service_udp_effect s s' at_ slot all_in b).mp h' with
  | .exhausted (read := read) (wait := wait) .. => exact absurd (hwait _ read _ wait) (by simp)
  | .later (row := row) (time := time) (read := read) (wait := wait) (not_yet := not_yet) =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
    refine ⟨h.write at_ slot hp hsL _ ?_ rfl rfl rfl, QNext.write hq h.inv.slots at_ slot hp hsL _ rfl rfl
      rfl rfl (fun _ => by simp only; scalar_tac)⟩
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }
  | .noDraw .. => exact ⟨h, hq⟩
  | .noRoute .. =>
    exact ⟨⟨Inv2.frame h.inv h.inv.slots rfl rfl (QKeep.same rfl), h.holds⟩, hq.same rfl rfl rfl⟩
  | .sent (row := row) (time := time) (draw := draw) (server := srv) (route := route)
      (d := delay) (s1 := s') (read := hp0) (pick := ho1) (delay := hdelay) (send := hs1) .. =>
        obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
        match (DnsEffect.Tick.udp_route_effect s slot all_in draw.id draw.port _).mp ho1 with
        | .found (read := read) (count := count) (below := below) (next := hnx) (ready := hrdy)
            (src := src) .. =>
        rw [hp0, ok_eq_ok] at read
        subst read
        have hsS : srv.val < S.val := Nat.lt_of_lt_of_le below (server_count_le _ _ count)
        have helig := DnsResolverInv.is_next_elig _ srv _ all_in hnx hsS
        simp only [htcp _ hp0, Bool.false_eq_true, ↓reduceIte] at helig
        have hcnt : srv.val < cntOf (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).request := by
          rw [← server_count_cnt _ _ count]; exact below
        match (DnsEffect.Tick.udp_source_effect s slot srv draw.id draw.port _).mp src with
        | .found (e := e) (remote := rem) (read := read) (toward := hrem) .. =>
        rw [hp0, ok_eq_ok] at read
        subst read
        have hm' : m ≤ delay.val := by
          match (DnsEffect.Tick.route_delay_effect s _ delay).mp hdelay with
          | .udp (predicted := pr) (delay := hd) .. =>
            obtain ⟨-, hdv⟩ := (DnsEffect.Lib.udp_delay_effect _ _ _).mp hd
            have := DnsEffect.Lib.udpDelay_ge s.config pr
            rw [← hdv, hi.config] at this; omega
        refine ⟨⟨send_inv2 s at_ slot srv _ draw delay all_in h.inv h.holds hL hp.1 hp.2 (fun p' hp' => ?_)
          hroom (fun _ _ _ => by omega) (fun _ _ key _ he => by cases he) s' hs1,
          send_qholds s slot srv _ draw delay all_in h.holds s' hs1⟩,
          send_qnext s at_ slot srv _ draw delay all_in h.inv h.holds hq hp (by omega) s' hs1⟩
        rw [hp0, ok_eq_ok] at hp'
        subst hp'
        refine { lt := hsS, udp := fun loc' rem' he => ?_, tcp := fun key he => by cases he }
        simp only [Route.Udp.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [DnsEffect.Lookup.ready_eq, ok_eq_ok] at hrdy
        unfold DnsEffect.Lookup.readyAt at hrdy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrdy
        obtain ⟨hs2, hle⟩ := hrdy
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
          rw [(s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).server_next.property]; exact hs2),
          Option.getD_some] at hle
        have hrem' : rem = (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).request.servers.val[srv.val]'(by
            rw [(s.lookups.rows.val[slot.val]'(by
              rw [s.lookups.rows.property]; exact hsL)).request.servers.property]; exact hsS) := by
          obtain ⟨_, hx⟩ := DnsResolverInv.arr_index _ _ _ hrem
          exact hx
        exact {
          server := hcnt, udp := htcp _ hp0, ep := by rw [hrem']; rfl, waited := hle,
          delay_ge := hm', room := helig }

theorem service_tcp_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : K m tr s) (hq : QNext s)
    (htw : 0 < s.config.tcp_wait.val) (hL : L.val < 2 ^ 16) (hp : LivePos s at_ slot)
    (htcp : ∀ p, Array.index_usize s.lookups.rows slot = ok p → p.tcp = true)
    (hroom : s.output.len.val < Q.val)
    (hopen : ∀ p, Array.index_usize s.lookups.rows slot = ok p → ∀ r,
      tick.open_choice p s.config s.opening s.opening_count all_in = ok r → r ≠ tick.OpenChoice.Nothing) :
    Ok (tick.Dns.service_tcp s at_ slot all_in) (fun r => K m tr r.2 ∧ QNext r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.service_tcp_effect s s' at_ slot all_in b).mp h' with
  | .noDraw .. => exact ⟨h, hq⟩
  | .noRoute .. =>
    exact ⟨⟨Inv2.frame h.inv h.inv.slots rfl rfl (QKeep.same rfl), h.holds⟩, hq.same rfl rfl rfl⟩
  | .wait .. => exact ⟨h, hq⟩
  | .opens (start := start) .. => exact start_open_K s at_ slot _ _ h hq hp _ start
  | .exhausted (read := hp0) (choice := hch) .. => exact absurd rfl (hopen _ hp0 _ hch)
  | .sent (draw := draw) (srv := srv) (key := key) (s1 := s') (pick := ho) (send := hs1) .. =>
        match (DnsEffect.Tick.tcp_route_effect s slot all_in draw.id _).mp ho with
        | .found (remote := remote) (read := read) (count := count) (below := below)
            (toward := toward) (conn := conn) .. =>
        have hsS : srv.val < S.val := Nat.lt_of_lt_of_le below (server_count_le _ _ count)
        match (DnsEffect.Tick.tcp_connection_effect s _ draw.id _).mp conn with
        | .found (i := i) (below := cbelow) (read := hci) (test := test) .. =>
        obtain ⟨hi, rfl⟩ := DnsResolverInv.arr_index _ _ _ hci
        set key := (s.connections.val[i.val]'(by rw [s.connections.property]; exact hi)).key
          with hkey
        have hc : s.connections.val[i.val]'(by rw [s.connections.property]; exact hi) ∈ connsOf s := by
          unfold connsOf
          exact List.mem_iff_getElem.mpr ⟨i.val, by rw [List.length_take, s.connections.property]; omega,
            by simp⟩
        refine ⟨⟨send_inv2 s at_ slot srv (Route.Tcp key) draw s.config.tcp_wait all_in h.inv h.holds hL
          hp.1 hp.2 (fun p' hp' => {
            lt := hsS
            udp := fun loc rem (he : Route.Tcp key = Route.Udp loc rem) => Route.noConfusion he
            tcp := fun _ _ => htcp p' hp' }) hroom
          (fun loc rem (he : Route.Tcp key = Route.Udp loc rem) => Route.noConfusion he)
          (fun p' hp' key' hs he => ?_) s' hs1,
          send_qholds s slot srv _ draw _ all_in h.holds s' hs1⟩,
          send_qnext s at_ slot srv _ draw _ all_in h.inv h.holds hq hp htw s' hs1⟩
        simp only [Route.Tcp.injEq] at he
        subst he
        rw [read, ok_eq_ok] at hp'
        subst hp'
        obtain ⟨b, hb, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff
          (s.connections.val[i.val]'(by rw [s.connections.property]; exact hi)).remote remote
        rw [DnsEffect.Table.clientTo_test] at test
        split at test
        · rw [hb, ok_eq_ok] at test
          obtain ⟨_, rfl⟩ := DnsResolverInv.arr_index _ _ _ toward
          rw [srcOf_conn s h.inv.keysOk _ hc]
          exact congrArg some (hiff.mp test)
        · rw [ok_eq_ok] at test; cases test

/-- The clause of `FailOk` for no servers, from a due lookup's row: what a
removed server rests on, and the sends the run shows when the lookup has
nothing queued. -/
theorem no_servers_reason {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (h : K m tr s) (p : Pending S A) (hp : p ∈ live s.lookups)
    (hnoq : ∀ xs, QueueProofs.Holds s.output xs → ¬ ∃ x ∈ xs, qIs p.request.handle x = true)
    (hall : ∀ j, j < cntOf p.request → RemovedBit p j ∨ s.config.retry_limit.val ≤ sentAt p j p.tcp) :
    FailOk s.config p.request (lifeOf tr p.request.handle) .NoServers s.now.val := by
  have hg := h.inv.rowsGood p hp
  obtain ⟨xs, hxs⟩ := h.holds
  have hnq := hnoq xs hxs
  have hqs : ∀ d, xs.filterMap (qsendOf p.request.handle d s.now.val) = [] := by
    intro d
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm =>
        simp only [qsendOf]
        split
        · rename_i hc; obtain ⟨rfl, -⟩ := hc; exact (hnq ⟨_, hx, by simp [qIs]⟩).elim
        · rfl
      | Tcp k => rfl
    | _ => rfl
  have hqt : ∀ d, xs.countP (qTcpTo s p.request.handle d) = 0 := by
    intro d
    rw [List.countP_eq_zero]
    intro x hx
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm => simp [qTcpTo]
      | Tcp k =>
        simp only [qTcpTo, decide_eq_true_eq, not_and]
        rintro rfl; exact (hnq ⟨_, hx, by simp [qIs]⟩).elim
    | _ => simp [qTcpTo]
  refine ⟨hg.cntPos, fun j hj hjc => ?_⟩
  rcases hall j hjc with hr | hs
  · rcases hg.removedOk j hj hjc hr with hu | he
    · exact Or.inl hu
    · exact Or.inr (Or.inl he)
  · right; right
    have hgetu : (p.udp_sends.val.getD j 0#u32) = p.udp_sends.val[j]'(by
        rw [p.udp_sends.property]; exact hj) := by
      rw [List.getD_eq_getElem]
    have hgett : (p.tcp_sends.val.getD j 0#u32) = p.tcp_sends.val[j]'(by
        rw [p.tcp_sends.property]; exact hj) := by
      rw [List.getD_eq_getElem]
    cases ht : p.tcp with
    | false =>
      left
      simp only [sentAt, ht, Bool.false_eq_true, ↓reduceIte, hgetu] at hs
      have h1 := h.inv.counted xs hxs p hp j hj hjc
      have h2 := h.inv.countedGe xs hxs p hp j hj hjc
      have h3 := h.inv.sendsCap p hp j hj hjc
      unfold recordOfServer at h1 h2
      rw [hqs, List.append_nil] at h1 h2
      omega
    | true =>
      right
      simp only [sentAt, ht, ↓reduceIte, hgett] at hs
      have h1 := h.inv.tcpGe xs hxs p hp j hj hjc
      rw [hqt, Nat.add_zero] at h1
      omega

/-- The facts every serviced branch of `service_one` starts from: the row is
live, good, and its server count is the request's. -/
theorem service_one_row {m : Nat} {tr : List (LEv S)} (s : Dns L S A C Q P X) (at_ slot : Usize)
    (h : K m tr s) (hp : LivePos s at_ slot) (hsL : slot.val < L.val) :
    (live s.lookups)[at_.val]? =
        some (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) ∧
      RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle)
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
  obtain ⟨_, hpl⟩ := livePos_row h.inv.slots hp
  exact ⟨hpl, h.inv.rowsGood _ (List.mem_of_getElem? hpl)⟩

theorem service_one_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (at_ : Usize)
    (hi : Inv cfg d s) (h : K m tr s) (hq : QNext s) (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.service_one s at_) (fun r => K m tr r.2 ∧ QNext r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.service_one_effect s s' at_ b).mp h' with
  | .outside .. => exact ⟨h, hq⟩
  | .waiting .. => exact ⟨h, hq⟩
  | .full .. => exact ⟨h, hq⟩
  | .noServers (slot := slot) (first := first) (count := count) (row := row) (allIn := allIn)
      (find := hslot) (read := hp0) (ready := ready) (none := hge) (finish := finish) .. =>
    -- RFC 1035 7.1: no server is left
    have hp : LivePos s at_ slot := ⟨hat, hslot⟩
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨hpl, hg⟩ := service_one_row s at_ slot h hp hsL
    have hpm := List.mem_of_getElem? hpl
    have hiv : count.val = cntOf (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request := server_count_cnt _ _ ready.servers
    have hall' := no_next_servers _ hg allIn first ready.round ready.firstNext (by scalar_tac)
    have hwhy : ∀ p', (live s.lookups)[at_.val]? = some p' →
        FailReason s.config tr p'.request.handle .NoServers s.now.val := by
      intro p' hp'
      rw [hpl] at hp'; cases hp'
      refine FailReason.rests (List.prefix_refl tr) (h.inv.begun _ hpm).1 ?_
      refine no_servers_reason s h _ hpm (fun xs hxs hex => ready.due ?_) hall'
      have := hq xs hxs _ hpm hex
      scalar_tac
    have frun := (DnsEffect.Tick.finish_effect s s' at_ _).mp finish
    have hn1 : s'.now = s.now := frun.same .now (by decide)
    have hsub : ∀ p ∈ live s'.lookups, p ∈ live s.lookups := by
      match frun with
      | .outside .. => exact fun x hx => hx
      | .failed (remove := remove) (enqueue := enqueue) .. =>
        obtain ⟨-, hlive⟩ := remove_at_live _ _ _ h.inv.slots at_ hat remove
        obtain ⟨_, _, -, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp enqueue
        intro x hx
        simp only at hx
        rw [hlive] at hx
        exact List.mem_of_mem_eraseIdx hx
    obtain ⟨-, -, hfrom⟩ := finish_queue s at_ _ h.holds s' finish
    exact ⟨finish_K s at_ _ h hat hwhy s' finish, hq.of_sub hsub hn1 hfrom⟩
  | .tcp (slot := slot) (first := first) (count := count) (row := row) (allIn := allIn)
      (find := hslot) (read := hp0) (ready := ready) (some := hlt) (overTcp := ht) (serve := serve) .. =>
    have hp : LivePos s at_ slot := ⟨hat, hslot⟩
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨hpl, hg⟩ := service_one_row s at_ slot h hp hsL
    have hiv : count.val = cntOf (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request := server_count_cnt _ _ ready.servers
    have hlt' : first.val < cntOf (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request := by scalar_tac
    exact service_tcp_K s at_ slot allIn h hq (by rw [hi.config]; exact htw) hL hp
      (fun p' hp' => by rw [hp0, ok_eq_ok] at hp'; subst hp'; exact ht) (room_lt s ready.room)
      (fun p' hp' r' hr' => by
        rw [hp0, ok_eq_ok] at hp'; subst hp'
        exact open_choice_some _ _ hg _ _ _ first ready.firstNext hlt' r' hr') (b, s') serve
  | .udp (slot := slot) (first := first) (count := count) (row := row) (allIn := allIn)
      (find := hslot) (read := hp0) (ready := ready) (some := hlt) (overUdp := ht) (serve := serve) .. =>
    have hp : LivePos s at_ slot := ⟨hat, hslot⟩
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨hpl, hg⟩ := service_one_row s at_ slot h hp hsL
    have hiv : count.val = cntOf (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request := server_count_cnt _ _ ready.servers
    have hlt' : first.val < cntOf (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request := by scalar_tac
    exact service_udp_K s at_ slot allIn hi h hq hm hm0 hL hp
      (fun p' hp' => by rw [hp0, ok_eq_ok] at hp'; subst hp'; exact ht) (room_lt s ready.room)
      (fun p' hp' w hw => by
        rw [hp0, ok_eq_ok] at hp'; subst hp'
        exact udp_wait_some _ _ hg _ first ready.firstNext hlt' w hw) (b, s') serve

/-- The rounds of `service` keep the invariant, `K` and `QNext`. -/
theorem service_steps_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16)
    {s s' : Dns L S A C Q P X} {at_ : Usize} (steps : DnsEffect.Tick.ServiceSteps s at_ s')
    (hi : Inv cfg d s) (hk : K m tr s) (hq : QNext s) : K m tr s' := by
  match steps with
  | .done .. => exact hk
  | .left (within := within) (serve := serve) (rest := rest) .. =>
    obtain ⟨hk1, hq1⟩ := service_one_K _ _ hi hk hq hm hm0 htw hL within (true, _) serve
    exact service_steps_K hm hm0 htw hL rest (service_one_inv _ _ hi (true, _) serve) hk1 hq1
  | .kept (within := within) (serve := serve) (rest := rest) .. =>
    obtain ⟨hk1, hq1⟩ := service_one_K _ _ hi hk hq hm hm0 htw hL within (false, _) serve
    exact service_steps_K hm hm0 htw hL rest (service_one_inv _ _ hi (false, _) serve) hk1 hq1

theorem service_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (hi : Inv cfg d s)
    (h : K m tr s) (hq : QNext s) (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) :
    Ok (tick.Dns.service s) (fun s' => K m tr s') := fun s' h' =>
  service_steps_K hm hm0 htw hL ((DnsEffect.Tick.service_effect s s').mp h') hi h hq

/-- What `outstanding` keeps: `K`, every part but the queue, and, when it says
no, a queue in which nothing writes on the connection. -/
structure OutstandingK (m : Nat) (tr : List (LEv S)) (s s' : Dns L S A C Q P X) (key : U64)
    (b : Bool) : Prop where
  k : K m tr s'
  lookups : s'.lookups = s.lookups
  now : s'.now = s.now
  config : s'.config = s.config
  connections : s'.connections = s.connections
  connection_count : s'.connection_count = s.connection_count
  quiet : b = false → ∀ xs, QueueProofs.Holds s'.output xs → ∀ x ∈ xs, usesKey key x = false

/-- `outstanding` puts the queue back as it was, and when it says no, no
queued output writes on the connection. -/
theorem outstanding_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (key : U64) (h : K m tr s) :
    Ok (wake.Dns.outstanding s key) (fun r => OutstandingK m tr s r.2 key r.1) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Wake.outstanding_effect s key (b, s')).mp h' with
  | .lookup .. =>
    exact {
      k := h
      lookups := rfl
      now := rfl
      config := rfl
      connections := rfl
      connection_count := rfl
      quiet := fun hf => by cases hf }
  | .queued (b := b) (q := q) (scan := scan) .. =>
    obtain ⟨xs, hxs⟩ := h.holds
    have walk := (DnsEffect.Table.queue_any_effect _ s.output key (b, q)).mp scan
    have hh' : QueueProofs.Holds q xs := walk.holds hxs (fun x _ => uses_test key x)
    have hb : b = xs.any (usesKey key) := walk.found hxs (fun x _ => uses_test key x)
    subst hb
    refine {
      k := ⟨Inv2.frame h.inv h.inv.slots rfl rfl (fun ys hys => ⟨xs, hxs, by
        rw [QueueProofs.holds_unique _ _ _ hys hh'], fun hh why hm => Or.inl (by
          rwa [QueueProofs.holds_unique _ _ _ hys hh'] at hm)⟩), _, hh'⟩
      lookups := rfl
      now := rfl
      config := rfl
      connections := rfl
      connection_count := rfl
      quiet := fun hf ys hys x hx => ?_ }
    simp only at hf hys
    rw [QueueProofs.holds_unique _ _ _ hys hh'] at hx
    rw [List.any_eq_false] at hf
    simpa using hf x hx

theorem close_if_idle_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : K m tr s) :
    Ok (tick.Dns.close_if_idle s at_) (fun r => K m tr r.2 ∧ r.2.now = s.now) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.close_if_idle_effect s s' at_ b).mp h' with
  | .outside .. => exact ⟨h, rfl⟩
  | .early .. => exact ⟨h, rfl⟩
  | .active .. => exact ⟨h, rfl⟩
  | .awaited .. => exact ⟨h, rfl⟩
  | .busy (outstanding := outstanding) .. =>
    have o := outstanding_K s _ h (true, s') outstanding
    exact ⟨o.k, o.now⟩
  | .full (outstanding := outstanding) .. =>
    have o := outstanding_K s _ h (false, s') outstanding
    exact ⟨o.k, o.now⟩
  | .closed (conn := c) (s1 := s1) (count := i1) (conns := a) (outstanding := outstanding)
      (remove := hrem) (enqueue := hs2) .. =>
    have o := outstanding_K s _ h (false, s1) outstanding
    have h1 := o.k
    have hcon := remove_conns s1 c.key i1 a hrem
    have hkeys : (connsOf { s1 with connection_count := i1, connections := a }).Pairwise
        (fun a b => a.key ≠ b.key) := by
      rw [hcon]; exact h1.1.keysOk.filter _
    have hsrc : ∀ xs, QueueProofs.Holds s1.output xs → ∀ x ∈ xs, ∀ hh r id q o,
        x = .Query hh r id q o →
        srcOf { s1 with connection_count := i1, connections := a } r = srcOf s1 r := by
      intro xs hxs x hx hh r id q o' hxe
      cases r with
      | Udp l rm => rfl
      | Tcp k =>
        have hk : k ≠ c.key := by
          have := o.quiet rfl xs hxs x hx
          subst hxe
          simpa [usesKey] using this
        by_cases hex : ∃ c' ∈ connsOf s1, c'.key = k
        · obtain ⟨c', hc', rfl⟩ := hex
          have hc'' : c' ∈ connsOf { s1 with connection_count := i1, connections := a } := by
            rw [hcon]; exact List.mem_filter.mpr ⟨hc', by simpa using hk⟩
          rw [srcOf_conn _ hkeys c' hc'', srcOf_conn _ h1.1.keysOk c' hc']
        · have hno : ∀ c' ∈ connsOf s1, c'.key ≠ k := fun c' hc' he => hex ⟨c', hc', he⟩
          rw [srcOf_none _ k hno, srcOf_none _ k (fun c' hc' => by
            rw [hcon] at hc'; exact hno c' (List.mem_filter.mp hc').1)]
    refine ⟨K.enqueue_nf _ (Queued.Close c.key) rfl rfl
      ⟨Inv2.conns h1.1 i1 a hkeys (fun xs hxs x hx hh r id q o hxe d hd => by
        rw [hsrc xs hxs x hx hh r id q o hxe]; exact hd), h1.2⟩ s' hs2, ?_⟩
    exact Eq.trans ((DnsEffect.Dns.enqueue_frame hs2) .now (by decide)) o.now

private theorem close_idle_steps_K {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} {at_ : Usize} (steps : DnsEffect.Tick.CloseIdleSteps s at_ s')
    (h : K m tr s) : K m tr s' := by
  match steps with
  | .done .. => exact h
  | .closed (close := close) (rest := rest) .. =>
    exact close_idle_steps_K rest (close_if_idle_K _ _ h (true, _) close).1
  | .kept (close := close) (rest := rest) .. =>
    exact close_idle_steps_K rest (close_if_idle_K _ _ h (false, _) close).1

theorem close_idle_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (h : K m tr s) : Ok (tick.Dns.close_idle s) (K m tr) := fun s' h' =>
  close_idle_steps_K ((DnsEffect.Tick.close_idle_effect s s').mp h') h

/-- A tick from a state with no query queued, whose lookups' work is all
accounted (`WF`), keeps `Inv2`. -/
theorem tick_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (elapsed : U64)
    (hi : Inv cfg d s) (h : J m tr s) (hw : WF tr s) (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) :
    Ok (tick.Dns.tick s elapsed) (K m tr) := by
  intro s' h'
  match (DnsEffect.Tick.tick_effect s s' elapsed).mp h' with
  | .run (advance := advance) (service := service) (closeIdle := closeIdle) .. =>
    obtain ⟨hj1, -⟩ := advance_J s elapsed h hw _ advance
    have hi1 := advance_inv s elapsed hi _ advance
    have hk2 := service_K _ hi1 (K.of_J hj1) (QNext.of_noq hj1.noq) hm hm0 htw hL _ service
    exact close_idle_K _ hk2 s' closeIdle

end DnsResolverLog
