import DnsEngine.Lemmas.Resolver.LogInv.Base
import DnsEngine.Lemmas.Names.WithCase
import DnsEngine.Effect.Tick.Send
import DnsEngine.Effect.Dns.Question
import DnsEngine.Effect.Lookup.Record
import DnsEngine.Effect.Queue.Push

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsResolverLog
open DnsResolverInv DnsEngineCancel
open Classical

variable {L S A C Q P X : Usize}

/-- What a UDP `send` to server `srv` of row `p`, to `rem` with retry wait
`delay`, needs: the server is one of the lookup's, the lookup is over UDP,
`rem` is that server, the server's own wait has passed, the wait is at least
`m`, and the server has had fewer than `retry_limit` queries. -/
structure UdpSendOk (m : Nat) (s : Dns L S A C Q P X) (p : Pending S A) (srv : Usize)
    (hs : srv.val < S.val) (rem : Endpoint) (delay : U64) : Prop where
  server : srv.val < cntOf p.request
  udp : p.tcp = false
  ep : epOf rem = serverOf p.request srv.val hs
  waited : (p.server_next.val[srv.val]'(by rw [p.server_next.property]; exact hs)).val ≤ s.now.val
  delay_ge : m ≤ delay.val
  room : (p.udp_sends.val[srv.val]'(by rw [p.udp_sends.property]; exact hs)).val <
    s.config.retry_limit.val

/-- What a `send` to server `srv` of row `p` on `route` needs: a server below
`S`, what a UDP send needs, and a lookup over TCP for a TCP send. -/
structure SendOk (m : Nat) (s : Dns L S A C Q P X) (p : Pending S A) (srv : Usize)
    (route : Route) (delay : U64) : Prop where
  lt : srv.val < S.val
  udp : ∀ loc rem, route = .Udp loc rem → UdpSendOk m s p srv lt rem delay
  tcp : ∀ key, route = .Tcp key → p.tcp = true

/-- A query of the lookup `h` on `route` is a UDP query to `d`, for the
lookup `h'`. -/
structure SendsTo (route : Route) (d : Dns.Endpoint) (h h' : U64) : Prop where
  udp : ∃ loc rem, route = .Udp loc rem ∧ epOf rem = d
  handle : h = h'

/-- `send` from the live lookup at list position `at_`, to its server `srv`:
the row records the send, and the query, for the lookup's handle and
question, is queued. Over UDP the route goes to the server's endpoint, the
server's own wait has passed and the retry wait is at least `m`. -/
theorem send_inv2 {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot srv : Usize) (route : Route) (draw : Draw) (delay : U64)
    (all_in : Bool) (h : Inv2 m tr s) (hQ : ∃ xs, QueueProofs.Holds s.output xs)
    (hL : L.val < 2 ^ 16) (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hrow : ∀ p, Array.index_usize s.lookups.rows slot = ok p → SendOk m s p srv route delay)
    (hroom : s.output.len.val < Q.val) (hdelay : ∀ loc rem, route = .Udp loc rem → 0 < delay.val)
    (hsrcT : ∀ p, Array.index_usize s.lookups.rows slot = ok p → ∀ key (hs : srv.val < S.val),
      route = .Tcp key → srcOf s (.Tcp key) = some (serverOf p.request srv.val hs)) :
    Ok (tick.Dns.send s slot srv route draw delay all_in) (Inv2 m tr) := by
  intro s' h'
  match (DnsEffect.Tick.send_effect _ _ _ _ _ _ _ _).mp h' with
  | .outside .. => exact h
  | .sent (row := p) (row' := p2) (row1 := p3) (att := att) (s1 := s1) (q := question)
      (cased := cased) (read := hp) (attempt := attempt) (record := hrec) (touch := htouch)
      (ask := hq) (with_case := hwc) (reread := hp3) (enqueue := h') .. =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
    have hsend := hrow p hp; have hsS := hsend.lt; have hudp := hsend.udp; have htcp := hsend.tcp
    have hsa := rowAt_slot _ _ h.slots at_ slot hat hslot; obtain ⟨o, ho, hso⟩ := hsa.order; have hrowAt := hsa.row
    have hpl : (live s.lookups)[at_.val]? = some p := by
      rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
        List.getElem?_eq_getElem]
    have _hrl := record_log p p2 srv _ delay _ _ hrec
    have hreq := _hrl.request; have hcur := _hrl.current; have htcp2 := _hrl.tcp
    have hun := _hrl.udp_arm; have hut := _hrl.tcp_unchanged
    have hcnt := DnsEffect.Lookup.Record.counts
      ((DnsEffect.Lookup.record_effect _ _ _ _ _ _ _).mp hrec)
    have _hs12 := touch_frame _ route s1 htouch; have e1 := _hs12.lookups; have e2 := _hs12.output
    have e3 := _hs12.now; have e4 := _hs12.draw; have e5 := _hs12.config
    have e6 := _hs12.connection_count; have e7 := _hs12.conn_ids
    simp only [DnsResolverRecord.withRow] at e1 e2 e3 e4 e5 e6 e7
    -- the row the query is read from is the recorded one
    have hrows1 : s1.lookups.rows = s.lookups.rows.set slot p2 := by rw [e1]
    have hp3' : p3 = p2 := by
      rw [hrows1] at hp3
      rw [DnsEngineTakeReplyRetry.index_set _ slot p2 hsL, ok_eq_ok] at hp3
      exact hp3.symm
    subst hp3'
    have hq' : question = questionOf p3 := by
      have h16 : slot.val < 2 ^ 16 := by omega
      have hcast : UScalar.cast .Usize (UScalar.cast .U16 slot) = slot := by
        apply UScalar.eq_of_val_eq
        scalar_tac
      match (DnsEffect.Lib.question_effect _ _ _).mp hq with
      | .root (out := out) .. =>
        exfalso
        have : (UScalar.cast .U16 slot).val = slot.val := by scalar_tac
        omega
      | .row (read := read) .. =>
        rw [hcast] at read
        change Array.index_usize s1.lookups.rows slot = ok _ at read
        rw [hrows1, DnsEngineTakeReplyRetry.index_set _ slot p3 hsL, ok_eq_ok] at read
        subst read
        rfl
    -- the new live rows: the recorded row in place of the old one
    have hlive' : live s1.lookups = (live s.lookups).set at_.val p3 := by
      rw [e1]
      have := set_live s.lookups h.slots slot p3 at_.val o ho hso
      simp only [hat, ↓reduceIte] at this
      exact this
    have hsl' : SlotsOk s1.lookups := by rw [e1]; exact h.slots.frame rfl rfl
    have hat' : at_.val < (live s.lookups).length := by rw [live_length _ h.slots]; exact hat
    have hmem3 : p3 ∈ live s1.lookups := by rw [hlive']; exact List.mem_set hat' p3
    -- the rows other than the recorded one are the old ones, with other handles
    have hother : ∀ y ∈ live s1.lookups, y = p3 ∨ (y ∈ live s.lookups ∧
        y.request.handle ≠ p.request.handle) := by
      intro y hy
      rw [hlive'] at hy
      obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
      by_cases hka : k = at_.val
      · subst hka; left; rw [← hky]; simp
      · right
        have hk' : k < (live s.lookups).length := by simpa using hk
        have hyk : y = (live s.lookups)[k] := by
          rw [← hky, List.getElem_set]; simp [Ne.symm hka]
        refine ⟨hyk ▸ List.getElem_mem hk', ?_⟩
        rw [hyk]
        have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) h.handles hat' hk'
          hka
        have hp' : (live s.lookups)[at_.val] = p := Option.some.inj
          ((List.getElem?_eq_getElem hat').symm.trans hpl)
        rw [hp'] at this
        exact this
    have hold : ∀ x ∈ live s.lookups, ∃ y ∈ live s1.lookups, y.request = x.request ∧
        y.current = x.current := by
      intro x hx
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
      by_cases hka : k = at_.val
      · subst hka
        have hp' : (live s.lookups)[at_.val] = p := Option.some.inj
          ((List.getElem?_eq_getElem hk).symm.trans hpl)
        exact ⟨p3, hmem3, by rw [← hkx, hp', hreq], by rw [← hkx, hp', hcur]⟩
      · refine ⟨x, ?_, rfl, rfl⟩
        rw [hlive', ← hkx]
        have : ((live s.lookups).set at_.val p3)[k]'(by simpa using hk) = (live s.lookups)[k] := by
          rw [List.getElem_set]; simp [Ne.symm hka]
        rw [← this]; exact List.getElem_mem _
    obtain ⟨xs, hxs⟩ := hQ
    have hxs1 : QueueProofs.Holds s1.output xs := by rw [e2]; exact hxs
    obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp h'
    set nq := Queued.Query p3.request.handle route draw.id { question with «name» := cased }
      (DnsEffect.Tick.sendOpt p) with hnq
    have hpush : fictionet_core.queue.Queue.push s1.output nq = ok (res, q2) := hpush
    have hq2 : ∀ ys, QueueProofs.Holds q2 ys → ys = xs ++ [nq] ∨ ys = xs := by
      intro ys hys
      obtain ⟨po⟩ := DnsEffect.Queue.push_named s1.output xs hxs1 nq
      match po with
      | { r := b, q' := q3, run := hpush', pushed := hcase } =>
      rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
      obtain ⟨-, rfl⟩ := hpush'
      cases hcase with
      | stored _ _ h3 =>
        exact Or.inl (QueueProofs.holds_unique _ _ _ hys h3)
      | full _ _ h3 =>
        subst h3; exact Or.inr (QueueProofs.holds_unique _ _ _ hys hxs1)
    -- what the new query adds to a server's record
    have hadd : ∀ h'' d, (xs ++ [nq]).filterMap (qsendOf h'' d s.now.val) =
        xs.filterMap (qsendOf h'' d s.now.val) ++
          (if SendsTo route d p.request.handle h''
            then [BEv.send s.now.val] else []) := by
      intro h'' d
      rw [List.filterMap_append]
      congr 1
      rw [hnq, hreq]
      cases route with
      | Udp loc rem =>
        have hiff : SendsTo (.Udp loc rem) d p.request.handle h'' ↔
            (p.request.handle = h'' ∧ epOf rem = d) := by
          constructor
          · intro hs
            obtain ⟨loc', rem', he, hd⟩ := hs.udp
            obtain ⟨rfl, rfl⟩ := Route.Udp.inj he
            exact ⟨hs.handle, hd⟩
          · rintro ⟨hh, hd⟩; exact { udp := ⟨loc, rem, rfl, hd⟩, handle := hh }
        simp only [List.filterMap_cons, List.filterMap_nil, qsendOf]
        by_cases hc : p.request.handle = h'' ∧ epOf rem = d
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hc))]
          simp only [hc, and_self, ↓reduceIte]
        · have hc' : ¬ SendsTo (.Udp loc rem) d p.request.handle h'' := fun h => hc (hiff.mp h)
          simp only [hc, hc', ↓reduceIte]
      | Tcp k =>
        have hc' : ¬ SendsTo (.Tcp k) d p.request.handle h'' := fun hs => by
          obtain ⟨_, _, he, _⟩ := hs.udp; cases he
        simp only [List.filterMap_cons, List.filterMap_nil, qsendOf, hc', ↓reduceIte]
    have hnow1 : s1.now = s.now := e3
    have hpmem : p ∈ live s.lookups := List.mem_of_getElem? hpl
    have hwadd : ∀ hh, workOf tr (xs ++ [nq]) hh =
        workOf tr xs hh + (if p.request.handle = hh then 1 else 0) := by
      intro hh
      unfold workOf
      rw [List.countP_append]
      simp only [hnq, hreq, List.countP_cons, List.countP_nil, qIs]
      by_cases he : p.request.handle = hh <;> simp [he]; omega
    have hrem3 := hcnt.work
    obtain ⟨hrm, hed, hpf, hatt⟩ := record_more p p3 srv _ delay _ _ hrec
    -- with room in the queue, the query is queued
    have hq2' : ∀ ys, QueueProofs.Holds q2 ys → ys = xs ++ [nq] := by
      intro ys hys
      obtain ⟨po⟩ := DnsEffect.Queue.push_named s1.output xs hxs1 nq
      match po with
      | { r := b, q' := q3, run := hpush', pushed := hcase } =>
      rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
      obtain ⟨-, rfl⟩ := hpush'
      cases hcase with
      | stored _ _ h3 =>
        exact QueueProofs.holds_unique _ _ _ hys h3
      | full hle _ _ =>
        have := hxs.1; omega
    have hRG : ∀ y ∈ live s1.lookups, RowGood s1.config (lifeOf tr y.request.handle) y := by
      intro y hy
      rw [e5]
      rcases hother y hy with rfl | ⟨hy, -⟩
      · have hg := h.rowsGood p hpmem
        rw [hreq]
        refine {
          removedOk := (fun j hj hjc hr => ?_),
          unreach := (fun j hj hjc hu => ?_),
          pref := (fun k hk => ?_),
          udpOnly := (fun ht a ha => ?_),
          attServers := (fun a ha loc rem hr => ?_),
          required := (fun hr => ?_),
          asked := (fun he => ?_),
          cntPos := (by rw [hreq]; exact hg.cntPos) }
        · rw [hreq] at hjc ⊢
          exact hg.removedOk j hj hjc (by unfold RemovedBit at hr ⊢; rw [hrm] at hr; exact hr)
        · rw [hreq] at hjc hu
          have := hg.unreach j hj hjc hu
          unfold RemovedBit at this ⊢; rw [hrm]; exact this
        · rw [hpf] at hk; cases hk
        · rcases hatt a ha with ha | rfl
          · exact hg.udpOnly (htcp2 ▸ ht) a ha
          · rw [attempt.onRoute]
            cases hrt : route with
            | Udp loc rem => exact ⟨loc, rem, rfl⟩
            | Tcp key =>
              have := htcp key hrt
              rw [htcp2] at ht; rw [this] at ht; cases ht
        · rcases hatt a ha with ha | rfl
          · rw [hreq]; exact hg.attServers a ha loc rem hr
          · rw [attempt.onRoute] at hr
            have hus := hudp loc rem hr; have hsrv := hus.server; have hre := hus.ep
            exact ⟨srv.val, hsS, by rw [hreq]; exact hsrv, by rw [hreq]; exact hre⟩
        · rw [hed]; exact hg.required (hreq ▸ hr)
        · rw [hreq]; exact hg.asked (hed ▸ he)
      · exact h.rowsGood y hy
    have hCG : ∀ ys, QueueProofs.Holds q2 ys → ∀ y ∈ live s1.lookups, ∀ j (hj : j < S.val),
        j < cntOf y.request → (y.udp_sends.val[j]'(by rw [y.udp_sends.property]; exact hj)).val ≤
          sendCount (recordOfServer tr ys s1.now.val y.request.handle (serverOf y.request j hj)) := by
      intro ys hys y hy j hj hjc
      rw [hq2' ys hys, hnow1]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [hcnt.udp j hj]
        rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq],
          hreq]
        have hb := h.countedGe xs hxs p hpmem j hj hjc'
        unfold recordOfServer at hb ⊢
        rw [hadd, ← List.append_assoc, sendCount_append]
        by_cases hc : SendsTo route (serverOf p.request j hj) p.request.handle p.request.handle
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          obtain ⟨loc, rem, hroute, hd⟩ := hc.udp
          have hus := hudp loc rem hroute; have hsrv := hus.server; have hpt := hus.udp; have hre := hus.ep
          have hjs : j = srv.val := by
            have := h.servers p hpmem j srv.val hj hsS hjc' hsrv
            have hh := hd.symm.trans hre
            unfold serverOf at hh
            exact this hh
          subst hjs
          simp only [hpt, and_self, ↓reduceIte, sendCount_send]
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          by_cases hc2 : j = srv.val ∧ p.tcp = false
          · exfalso
            obtain ⟨hjs, hpt⟩ := hc2
            cases hrt : route with
            | Udp loc rem =>
              have hus := hudp loc rem hrt; have hsrv := hus.server; have hre := hus.ep
              subst hjs
              exact hc { udp := ⟨loc, rem, hrt, hre⟩, handle := rfl }
            | Tcp key =>
              have := htcp key hrt
              rw [hpt] at this; cases this
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]; simp only [sendCount_nil, Nat.add_zero]; exact hb
      · have hb := h.countedGe xs hxs y hy j hj hjc
        unfold recordOfServer at hb ⊢
        rw [hadd]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hs : SendsTo _ _ _ _ => hyne hs.handle.symm)),
            List.append_nil]
        exact hb
    have hOK : ∀ ys, QueueProofs.Holds q2 ys → ∀ y ∈ live s1.lookups, y.request.edns = .Required →
        OptAll (lifeOf tr y.request.handle) y.request.handle ∧
          ∀ r id q opt, Queued.Query y.request.handle r id q opt ∈ ys → opt.isSome := by
      intro ys hys y hy hreqd
      rw [hq2' ys hys]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · rw [hreq] at hreqd ⊢
        obtain ⟨h1, h2⟩ := h.optOk xs hxs p hpmem hreqd
        refine ⟨h1, fun r id' q' opt' hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h2 r id' q' opt' hm
        · simp only [List.mem_singleton, hnq] at hm
          have hopt : opt' = DnsEffect.Tick.sendOpt p :=
            congrArg (fun x : Queued => match x with | .Query _ _ _ _ o => o | _ => none) hm
          subst hopt
          have he := (h.rowsGood p hpmem).required hreqd
          simp [DnsEffect.Tick.sendOpt, he]
      · obtain ⟨h1, h2⟩ := h.optOk xs hxs y hy hreqd
        refine ⟨h1, fun r id' q' opt' hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h2 r id' q' opt' hm
        · simp only [List.mem_singleton, hnq, Queued.Query.injEq] at hm
          exact absurd (hm.1.trans (by rw [hreq])) hyne
    have hFL : ∀ ys, QueueProofs.Holds q2 ys → ∀ hh w, Queued.Failed hh w ∈ ys →
        FailReason s1.config tr hh w s1.now.val := by
      intro ys hys hh w hm
      rw [hq2' ys hys] at hm
      rw [e5, hnow1]
      rcases List.mem_append.mp hm with hm | hm
      · exact h.fails xs hxs hh w hm
      · simp [hnq] at hm
    have hsrc1 : ∀ r, srcOf s1 r = srcOf s r := srcOf_congr e6 e7
    have hqt : ∀ hh d, qTcpTo s1 hh d = qTcpTo s hh d := by
      intro hh d; funext x; cases x with
      | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc1]
      | _ => rfl
    have hTG : ∀ ys, QueueProofs.Holds q2 ys → ∀ y ∈ live s1.lookups, ∀ j (hj : j < S.val),
        j < cntOf y.request → (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
          tcpSends (lifeOf tr y.request.handle) y.request.handle (serverOf y.request j hj) +
            ys.countP (qTcpTo s1 y.request.handle (serverOf y.request j hj)) := by
      intro ys hys y hy j hj hjc
      rw [hq2' ys hys, hqt, List.countP_append]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [hcnt.tcp j hj]
        rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq],
          hreq]
        have hb := h.tcpGe xs hxs p hpmem j hj hjc'
        by_cases hc2 : j = srv.val ∧ p.tcp = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          obtain ⟨hjs, hpt⟩ := hc2
          subst hjs
          cases hrt : route with
          | Udp loc rem =>
            have hus := hudp loc rem hrt; have hpf := hus.udp
            rw [hpt] at hpf; cases hpf
          | Tcp key =>
            have hsk := hsrcT p hp key hsS hrt
            have : [nq].countP (qTcpTo s p.request.handle (serverOf p.request srv.val hj)) = 1 := by
              simp [hnq, hrt, hreq, qTcpTo, hsk]
            rw [this]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2), Nat.add_zero]
          omega
      · have hb := h.tcpGe xs hxs y hy j hj hjc
        have : [nq].countP (qTcpTo s y.request.handle (serverOf y.request j hj)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz hzt
          simp only [List.mem_singleton] at hz
          subst hz
          cases route with
          | Udp loc rem => simp [hnq, qTcpTo] at hzt
          | Tcp key =>
            simp only [hnq, qTcpTo, decide_eq_true_eq] at hzt
            exact hyne (by rw [← hzt.1, hreq])
        rw [this, Nat.add_zero]; exact hb
    refine inv2_frame h (.dns .lookups :: .live :: .dns .output :: .dns .connections :: Inv2Part.unread)
      (by inv2_same) (fun f hf => ?_)
    cases f with
    | slots => exact hsl'
    | handles =>
      dsimp only [Inv2Fld.holds]
      have hmap : (live s1.lookups).map (fun a => a.request.handle) =
          (live s.lookups).map (fun a => a.request.handle) := by
        rw [hlive']
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
        split
        · rename_i hij; subst hij
          simp [hat', hreq]
          rw [Option.some.inj ((List.getElem?_eq_getElem hat').symm.trans hpl)]
        · rfl
      have := h.handles
      rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
      rwa [hmap]
    | begun =>
      intro y hy
      rcases hother y hy with rfl | ⟨hy, -⟩
      · rw [hreq]; exact h.begun p (List.mem_of_getElem? hpl)
      · exact h.begun y hy
    | servers =>
      intro y hy
      rcases hother y hy with rfl | ⟨hy, -⟩
      · rw [hreq]; exact h.servers p (List.mem_of_getElem? hpl)
      · exact h.servers y hy
    | queries =>
      intro ys hys hh r' id' q' opt' hm
      rcases hq2 ys hys with rfl | rfl
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨x, hx, xq⟩ := h.queries xs hxs hh r' id' q' opt' hm
          obtain ⟨y, hy, hyr, hyc⟩ := hold x hx
          exact ⟨y, hy, xq.of_same hyr hyc⟩
        · simp only [List.mem_singleton, hnq] at hm
          cases hm
          have hfc := DnsEngineNames.with_case_preserves_foldCase question.name cased draw.case hwc
          have hqc : QuestionOfCase (questionOf p3) { question with «name» := cased } :=
            ⟨by simp [hq'], by simp [hq'], by simpa [hq'] using hfc.1, by simpa [hq'] using hfc.2⟩
          refine ⟨p3, hmem3, { handle := rfl, question := hqc, server := fun loc rem he => ?_ }⟩
          have hus := hudp loc rem he; have hsrv := hus.server; have hre := hus.ep
          exact ⟨srv.val, hsS, by rw [hreq]; exact hsrv, by rw [hreq]; exact hre⟩
      · obtain ⟨x, hx, xq⟩ := h.queries ys hxs hh r' id' q' opt' hm
        obtain ⟨y, hy, hyr, hyc⟩ := hold x hx
        exact ⟨y, hy, xq.of_same hyr hyc⟩
    | backoff =>
      intro ys hys hh d
      simp only
      rw [hnow1]
      rcases hq2 ys hys with rfl | rfl
      · have hb := h.backoff xs hxs hh d
        unfold recordOfServer at hb ⊢
        rw [hadd, ← List.append_assoc]
        split
        · rename_i hc
          have hhd := hc.handle; obtain ⟨loc, rem, rfl, hd⟩ := hc.udp
          apply BOk.snoc_send hb
          intro t0 ht0
          have hus := hudp loc rem rfl; have hsrv := hus.server; have hpt := hus.udp; have hre := hus.ep; have hle := hus.waited; have hmd := hus.delay_ge
          subst hhd hd
          rw [hre] at ht0
          have := h.armed xs hxs p (List.mem_of_getElem? hpl) srv.val hsS hsrv t0 ht0
          omega
        · rw [List.append_nil]; exact hb
      · exact h.backoff ys hxs hh d
    | armed =>
      intro ys hys y hy j hj hjc t0 ht0
      simp only at hy ht0 ⊢
      rw [hnow1] at ht0
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · -- the recorded row
        have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rcases hq2 ys hys with rfl | rfl
        · unfold recordOfServer at ht0
          rw [hadd, ← List.append_assoc, hreq] at ht0
          split at ht0
          · rename_i hc
            obtain ⟨loc, rem, hroute, hd⟩ := hc.udp
            have hus := hudp loc rem hroute; have hsrv := hus.server; have hpt := hus.udp; have hre := hus.ep; have hle := hus.waited; have hmd := hus.delay_ge
            obtain ⟨hsn, hnx⟩ := hun hpt hsS
            have hjs : j = srv.val := by
              have := h.servers p (List.mem_of_getElem? hpl) j srv.val hj hsS hjc' hsrv
              have hh := hd.symm.trans hre
              unfold serverOf at hh
              exact this hh
            subst hjs
            rw [lastSend_snoc_send] at ht0
            cases ht0
            have : (y.server_next.val[srv.val]'(by rw [y.server_next.property]; exact hj)) =
                y.next := by
              simp only [hsn, List.getElem_set_self]
            rw [this, hnx, attempt.sentAt]
            omega
          · rename_i hc
            rw [List.append_nil] at ht0
            have := h.armed xs hxs p (List.mem_of_getElem? hpl) j hj hjc' t0 ht0
            cases hrt : route with
            | Tcp key =>
              simp only [hut (htcp key hrt)]; exact this
            | Udp loc rem =>
              have hus := hudp loc rem hrt; have hsrv := hus.server; have hpt := hus.udp; have hre := hus.ep; have hle := hus.waited; have hmd := hus.delay_ge
              obtain ⟨hsn, -⟩ := hun hpt hsS
              have hjs : j ≠ srv.val := by
                intro hjs; subst hjs
                exact hc { udp := ⟨loc, rem, hrt, hre⟩, handle := rfl }
              simp only [hsn, List.getElem_set_ne (Ne.symm hjs)]
              exact this
        · unfold recordOfServer at ht0
          rw [hreq] at ht0
          have := h.armed ys hxs p (List.mem_of_getElem? hpl) j hj hjc' t0 ht0
          cases hrt : route with
          | Tcp key => simp only [hut (htcp key hrt)]; exact this
          | Udp loc rem =>
            have hus := hudp loc rem hrt; have hsrv := hus.server; have hpt := hus.udp; have hre := hus.ep; have hle := hus.waited; have hmd := hus.delay_ge
            obtain ⟨hsn, hnx⟩ := hun hpt hsS
            by_cases hjs : j = srv.val
            · subst hjs
              have h1 : (y.server_next.val[srv.val]'(by rw [y.server_next.property]; exact hj)) =
                  y.next := by simp only [hsn, List.getElem_set_self]
              rw [h1, hnx, attempt.sentAt]
              omega
            · simp only [hsn, List.getElem_set_ne (Ne.symm hjs)]
              exact this
      · rcases hq2 ys hys with rfl | rfl
        · unfold recordOfServer at ht0
          rw [hadd] at ht0
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hs : SendsTo _ _ _ _ => hyne hs.handle.symm)),
              List.append_nil] at ht0
          exact h.armed xs hxs y hy j hj hjc t0 ht0
        · exact h.armed ys hxs y hy j hj hjc t0 ht0
    | counted =>
      -- RFC 1035 7.1: the recorded row counts its new query
      intro ys hys y hy j hj hjc
      simp only at hy ⊢
      rw [hnow1]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [hcnt.udp j hj]
        rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq],
          hreq]
        rcases hq2 ys hys with rfl | rfl
        · have hb := h.counted xs hxs p hpmem j hj hjc'
          unfold recordOfServer at hb ⊢
          rw [hadd, ← List.append_assoc, sendCount_append]
          split
          · rename_i hc
            obtain ⟨loc, rem, hroute, hd⟩ := hc.udp
            have hus := hudp loc rem hroute; have hsrv := hus.server; have hpt := hus.udp; have hre := hus.ep
            have hjs : j = srv.val := by
              have := h.servers p hpmem j srv.val hj hsS hjc' hsrv
              have hh := hd.symm.trans hre
              unfold serverOf at hh
              exact this hh
            subst hjs
            simp only [hpt, and_self, ↓reduceIte, sendCount_send]
            omega
          · simp only [sendCount_nil]
            omega
        · have hb := h.counted ys hxs p hpmem j hj hjc'
          omega
      · rcases hq2 ys hys with rfl | rfl
        · have hb := h.counted xs hxs y hy j hj hjc
          unfold recordOfServer at hb ⊢
          rw [hadd]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hs : SendsTo _ _ _ _ => hyne hs.handle.symm)),
              List.append_nil]
          exact hb
        · exact h.counted ys hxs y hy j hj hjc
    | strays =>
      intro ys hys y hy d hd
      simp only at hy ⊢
      rw [hnow1]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · rw [hreq] at hd ⊢
        rcases hq2 ys hys with rfl | rfl
        · have hb := h.strays xs hxs p hpmem d hd
          unfold recordOfServer at hb ⊢
          rw [hadd, ← List.append_assoc, sendCount_append, hb]
          split
          · rename_i hc
            obtain ⟨loc, rem, hroute, hdd⟩ := hc.udp
            have hus := hudp loc rem hroute; have hsrv := hus.server; have hre := hus.ep
            exact absurd (hre.symm.trans hdd) (hd srv.val hsS hsrv)
          · rfl
        · exact h.strays ys hxs p hpmem d hd
      · rcases hq2 ys hys with rfl | rfl
        · have hb := h.strays xs hxs y hy d hd
          unfold recordOfServer at hb ⊢
          rw [hadd]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hs : SendsTo _ _ _ _ => hyne hs.handle.symm)),
              List.append_nil]
          exact hb
        · exact h.strays ys hxs y hy d hd
    | sendsCap =>
      intro y hy j hj hjc
      simp only at hy ⊢
      rw [e5]
      rcases hother y hy with rfl | ⟨hy, -⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [hcnt.udp j hj]
        have hc := h.sendsCap p hpmem j hj hjc'
        split
        · rename_i hc2
          obtain ⟨rfl, hpt⟩ := hc2
          cases hrt : route with
          | Udp loc rem =>
            have hus := hudp loc rem hrt; have hlt := hus.room
            omega
          | Tcp key =>
            have := htcp key hrt
            rw [hpt] at this
            cases this
        · omega
      · exact h.sendsCap y hy j hj hjc
    | capped =>
      intro ys hys hh d hnl
      simp only at hnl ⊢
      rw [hnow1, e5]
      have hne : ¬ p.request.handle = hh := fun he => hnl p3 hmem3 (by rw [hreq, he])
      have hnl' : ∀ x ∈ live s.lookups, x.request.handle ≠ hh := fun x hx => by
        obtain ⟨y, hy, hyr, -⟩ := hold x hx
        rw [← hyr]
        exact hnl y hy
      rcases hq2 ys hys with rfl | rfl
      · have hb := h.capped xs hxs hh d hnl'
        unfold recordOfServer at hb ⊢
        rw [hadd]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hs : SendsTo _ _ _ _ =>
            hne hs.handle)), List.append_nil]
        exact hb
      · exact h.capped ys hxs hh d hnl'
    | worked =>
      intro ys hys y hy
      simp only at hy ⊢
      rw [e5]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hw := h.worked xs hxs p hpmem
        rw [hreq]
        rcases hq2 ys hys with rfl | rfl
        · rw [hwadd]; simp only [↓reduceIte]; omega
        · omega
      · rcases hq2 ys hys with rfl | rfl
        · rw [hwadd]; simp only [Ne.symm hyne, ↓reduceIte, Nat.add_zero]
          exact h.worked xs hxs y hy
        · exact h.worked ys hxs y hy
    | workCap =>
      intro ys hys hh hnl
      simp only at hnl ⊢
      rw [e5]
      have hne : ¬ p.request.handle = hh := fun he => hnl p3 hmem3 (by rw [hreq, he])
      have hnl' : ∀ x ∈ live s.lookups, x.request.handle ≠ hh := fun x hx => by
        obtain ⟨y, hy, hyr, -⟩ := hold x hx
        rw [← hyr]
        exact hnl y hy
      rcases hq2 ys hys with rfl | rfl
      · rw [hwadd]; simp only [hne, ↓reduceIte, Nat.add_zero]
        exact h.workCap xs hxs hh hnl'
      · exact h.workCap ys hxs hh hnl'
    | rowsGood => exact hRG
    | countedGe => exact hCG
    | optOk => exact hOK
    | fails => exact hFL
    | keysOk => exact keys_congr e6 e7 h.keysOk
    | tcpGe => exact hTG
    | _ => exact absurd hf (by decide)

/-! ## A row write that moves a server's next-send time -/

/-- A live row replaced by one with the same request and current name keeps
`Inv2` when its servers' next-send times keep the armed bound. -/
theorem Inv2.setRow' {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hsl : SlotsOk s'.lookups) (j0 : Nat)
    (p p' : Pending S A) (hp : (live s.lookups)[j0]? = some p)
    (hreq : p'.request = p.request) (hcur : p'.current = p.current)
    (hlive : live s'.lookups = (live s.lookups).set j0 p') (hnow : s'.now = s.now)
    (hq : s'.output = s.output)
    (harm : ∀ xs, QueueProofs.Holds s.output xs → ∀ j (hj : j < S.val), j < cntOf p.request →
      ∀ t0, lastSend (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj)) =
        some t0 → t0 + m ≤ (p'.server_next.val[j]'(by rw [p'.server_next.property]; exact hj)).val)
    (hus : p'.udp_sends = p.udp_sends) (hrm : p'.remaining.val ≤ p.remaining.val)
    (hkeep : RowKeeps tr s p p') (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hj0 : j0 < (live s.lookups).length := (List.getElem?_eq_some_iff.mp hp).1
  have hp0 : (live s.lookups)[j0] = p := (List.getElem?_eq_some_iff.mp hp).2
  -- the intermediate state with the row as it was but for `server_next`
  let p1 : Pending S A := { p' with server_next := p.server_next }
  have hother : ∀ y ∈ live s'.lookups, y = p' ∨ (y ∈ live s.lookups ∧
      y.request.handle ≠ p.request.handle) := by
    intro y hy
    rw [hlive] at hy
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
    by_cases hka : k = j0
    · subst hka; left; rw [← hky]; simp
    · right
      have hk' : k < (live s.lookups).length := by simpa using hk
      have hyk : y = (live s.lookups)[k] := by
        rw [← hky, List.getElem_set]; simp [Ne.symm hka]
      refine ⟨hyk ▸ List.getElem_mem hk', ?_⟩
      rw [hyk]
      have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) h.handles hj0 hk' hka
      rw [hp0] at this
      exact this
  have hold : ∀ x ∈ live s.lookups, ∃ y ∈ live s'.lookups, y.request = x.request ∧
      y.current = x.current := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    by_cases hka : k = j0
    · subst hka
      exact ⟨p', by rw [hlive]; exact List.mem_set hj0 p', by rw [← hkx, hp0, hreq],
        by rw [← hkx, hp0, hcur]⟩
    · refine ⟨x, ?_, rfl, rfl⟩
      rw [hlive, ← hkx]
      have : ((live s.lookups).set j0 p')[k]'(by simpa using hk) = (live s.lookups)[k] := by
        rw [List.getElem_set]; simp [Ne.symm hka]
      rw [← this]; exact List.getElem_mem _
  have hpm : p ∈ live s.lookups := List.mem_of_getElem? hp
  have hRG : ∀ y ∈ live s'.lookups, RowGood s'.config (lifeOf tr y.request.handle) y := by
    intro y hy
    rw [hcfg]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact hkeep.1 (h.rowsGood p hpm)
    · exact h.rowsGood y hy
  have hCG : ∀ xs, QueueProofs.Holds s'.output xs → ∀ y ∈ live s'.lookups, ∀ j (hj : j < S.val),
      j < cntOf y.request → (y.udp_sends.val[j]'(by rw [y.udp_sends.property]; exact hj)).val ≤
        sendCount (recordOfServer tr xs s'.now.val y.request.handle (serverOf y.request j hj)) := by
    intro xs hxs y hy j hj hjc
    rw [hnow]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      have := h.countedGe xs (hq ▸ hxs) p hpm j hj hjc'
      rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq], hreq]
      simp only [hus]; exact this
    · exact h.countedGe xs (hq ▸ hxs) y hy j hj hjc
  have hOK : ∀ xs, QueueProofs.Holds s'.output xs → ∀ y ∈ live s'.lookups,
      y.request.edns = .Required → OptAll (lifeOf tr y.request.handle) y.request.handle ∧
        ∀ r id q opt, Queued.Query y.request.handle r id q opt ∈ xs → opt.isSome := by
    intro xs hxs y hy hreqd
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at hreqd ⊢; exact h.optOk xs (hq ▸ hxs) p hpm hreqd
    · exact h.optOk xs (hq ▸ hxs) y hy hreqd
  have hFL : ∀ xs, QueueProofs.Holds s'.output xs → ∀ hh w, Queued.Failed hh w ∈ xs →
      FailReason s'.config tr hh w s'.now.val := by
    intro xs hxs hh w hm
    rw [hcfg, hnow]; exact h.fails xs (hq ▸ hxs) hh w hm
  have hTG : ∀ xs, QueueProofs.Holds s'.output xs → ∀ y ∈ live s'.lookups, ∀ j (hj : j < S.val),
      j < cntOf y.request → (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
        tcpSends (lifeOf tr y.request.handle) y.request.handle (serverOf y.request j hj) +
          xs.countP (qTcpTo s' y.request.handle (serverOf y.request j hj)) := by
    have hsrc1 : ∀ r, srcOf s' r = srcOf s r := srcOf_congr hconn.2 (by rw [hconn.1])
    have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
      intro hh d; funext x; cases x with
      | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc1]
      | _ => rfl
    intro xs hxs y hy j hj hjc
    rw [hqt]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      have := h.tcpGe xs (hq ▸ hxs) p hpm j hj hjc'
      rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq], hreq]
      simp only [hkeep.2]; exact this
    · exact h.tcpGe xs (hq ▸ hxs) y hy j hj hjc
  refine inv2_frame h (.dns .lookups :: .live :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_)
  cases f with
  | slots => exact hsl
  | handles =>
    dsimp only [Inv2Fld.holds]
    have hmap : (live s'.lookups).map (fun a => a.request.handle) =
        (live s.lookups).map (fun a => a.request.handle) := by
      rw [hlive]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
      split
      · rename_i hij; subst hij
        simp [hj0, hreq, hp0]
      · rfl
    have := h.handles
    rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
    rwa [hmap]
  | begun =>
    intro y hy
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact h.begun p (List.mem_of_getElem? hp)
    · exact h.begun y hy
  | servers =>
    intro y hy
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact h.servers p (List.mem_of_getElem? hp)
    · exact h.servers y hy
  | queries =>
    intro xs hxs hh r' id' q' opt' hm
    obtain ⟨x, hx, xq⟩ := h.queries xs (hq ▸ hxs) hh r' id' q' opt' hm
    obtain ⟨y, hy, hyr, hyc⟩ := hold x hx
    exact ⟨y, hy, xq.of_same hyr hyc⟩
  | armed =>
    intro xs hxs y hy j hj hjc t0 ht0
    rw [hnow] at ht0
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at ht0 hjc
      exact harm xs (hq ▸ hxs) j hj hjc t0 ht0
    · exact h.armed xs (hq ▸ hxs) y hy j hj hjc t0 ht0
  | counted =>
    intro xs hxs y hy j hj hjc
    rw [hnow]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq], hreq]
      simp only [hus]
      exact h.counted xs (hq ▸ hxs) p hpm j hj hjc'
    · exact h.counted xs (hq ▸ hxs) y hy j hj hjc
  | strays =>
    intro xs hxs y hy d hd
    rw [hnow]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at hd ⊢
      exact h.strays xs (hq ▸ hxs) p hpm d hd
    · exact h.strays xs (hq ▸ hxs) y hy d hd
  | sendsCap =>
    intro y hy j hj hjc
    rw [hcfg]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      simp only [hus]
      exact h.sendsCap p hpm j hj hjc'
    · exact h.sendsCap y hy j hj hjc
  | capped =>
    intro xs hxs hh d hnl
    rw [hnow, hcfg]
    refine h.capped xs (hq ▸ hxs) hh d (fun x hx => ?_)
    obtain ⟨y, hy, hyr, -⟩ := hold x hx
    rw [← hyr]
    exact hnl y hy
  | worked =>
    intro xs hxs y hy
    rw [hcfg]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]
      have := h.worked xs (hq ▸ hxs) p hpm
      omega
    · exact h.worked xs (hq ▸ hxs) y hy
  | workCap =>
    intro xs hxs hh hnl
    rw [hcfg]
    refine h.workCap xs (hq ▸ hxs) hh (fun x hx => ?_)
    obtain ⟨y, hy, hyr, -⟩ := hold x hx
    rw [← hyr]
    exact hnl y hy
  | rowsGood => exact hRG
  | countedGe => exact hCG
  | optOk => exact hOK
  | tcpGe => exact hTG
  | _ => exact absurd hf (by decide)

theorem qsends_noq (h : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued)
    (hx : ∀ x ∈ xs, isQuery x = false) : xs.filterMap (qsendOf h d now) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx'
  have := hx x hx'
  cases x <;> simp_all [isQuery, qsendOf]

/-- `replied` for server `k` of the live lookup at position `at_`: with
nothing queued and a reply from that server last in its record, its
next-send time becomes the clock. -/
theorem replied_inv2 {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot k : Usize) (h : Inv2 m tr s) (hnq : NoQ s)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hrep : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ hk : k.val < S.val,
      k.val < cntOf p.request →
      lastSend ((lifeOf tr p.request.handle).filterMap
        (bevOf p.request.handle (serverOf p.request k.val hk))) = none) :
    Ok (reply.Dns.replied s slot k) (fun s' => Inv2 m tr s' ∧ NoQ s') := by
  intro s' h'
  have hsa := rowAt_slot _ _ h.slots at_ slot hat hslot; obtain ⟨o, ho, hso⟩ := hsa.order; have hsL := hsa.lt; have hrowAt := hsa.row
  have hl : slot.val < s.lookups.rows.val.length := by rw [s.lookups.rows.property]; exact hsL
  set p := s.lookups.rows.val[slot.val]'hl
  have hpl : (live s.lookups)[at_.val]? = some p := by
    rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem]
  obtain ⟨sn, hrs, hsn, hsn'⟩ := DnsEngineTakeReplyServer.replied_spec s slot k p
    (List.getElem?_eq_getElem hl)
  rw [hrs, ok_eq_ok] at h'
  subst h'
  refine ⟨?_, hnq⟩
  refine Inv2.setRow' h ?_ at_.val p { p with server_next := sn } hpl rfl rfl ?_ rfl rfl ?_ rfl
    (Nat.le_refl _) (RowKeeps.of_keep Keep.of) rfl
  · exact h.slots.frame rfl rfl
  · have := set_live s.lookups h.slots slot { p with server_next := sn } at_.val o ho hso
    simp only [hat, ↓reduceIte] at this; exact this
  intro xs hxs j hj hjc t0 ht0
  have hq0 := qsends_noq p.request.handle (serverOf p.request j hj) s.now.val xs (hnq xs hxs)
  by_cases hjk : j = k.val
  · subst hjk
    unfold recordOfServer at ht0
    rw [hq0, List.append_nil, hrep p hpl hj hjc] at ht0
    cases ht0
  · have := h.armed xs hxs p (List.mem_of_getElem? hpl) j hj hjc t0 ht0
    by_cases hkS : k.val < S.val
    · simp only [hsn hkS, List.getElem_set_ne (Ne.symm hjk)]; exact this
    · simp only [hsn' hkS]; exact this

end DnsResolverLog
