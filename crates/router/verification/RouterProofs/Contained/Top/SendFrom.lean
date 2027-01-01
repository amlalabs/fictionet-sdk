import RouterProofs.Contained.Top.SendFromFrames
import RouterProofs.Effect.Router.Basic
import RouterProofs.Effect.Queue.HasSent
import FictionetRouter.Groups.router_Router_send_from_loop
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import FictionetRouter.Groups.router_Router_send_waiting
import CoreProofs.Lemmas.Loop.For

/-! # Containment for `router.Router.{send_from, send_waiting}`

Refines `send_from_loop`, `send_from`, `send_waiting_loop`, and `send_waiting`
to `RouterAccept.Moves` (`Step.sends`, `Step.looks`, `Step.drops`) and device
frame recording (`SendRecordDelta`), parameterized by `LinkHeaderContract` and
`SlotSendReady` (carrying the explicit non-overflow IPv4 fragment-offset
premise). -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open RouterProofs.Contained.Packets
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

private theorem usize_ge_iff (a b : Usize) : (a >= b) ↔ b.val ≤ a.val := by scalar_tac

section SendFromProofs

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
  (rule : rules.Rule R)
  {LinkInv : List (interface.Port (Recorded D)) → View R → Prop}

include hPorts hSlots

/-- Shared core refinement of `router.Router.send_from_loop` for any slot `at_`
(both queued waiting slots and unqueued `at_hand` slots), parameterized by a
queue invariant `Q` preserved by `Queue.has_sent` and `Queue.is_asked`. -/
theorem send_from_loop_core
    (t t' : table.Table Ports Routes) (q q' : queue.Queue Slots)
    (at_ : Usize) (b allowFresh : Bool) (now : Instant) (ms : U64)
    (port : Usize) (next_hop : fictionet_core.addresses.Address) (sent : Usize)
    (res : router.Sent) (v : View R)
    (hlink : LinkHeaderContract LinkInv port)
    (Q : queue.Queue Slots → Prop)
    (hhs : ∀ q1 q2 sent1, Q q1 → at_.val < (slotsIn q1.slots).length →
      queue.Queue.has_sent slotRoom q1 at_ sent1 = ok q2 → Q q2)
    (hia : ∀ q1 q2, Q q1 → at_.val < (slotsIn q1.slots).length →
      queue.Queue.is_asked slotRoom q1 at_ = ok q2 → Q q2)
    {heldBefore heldAfter : List Kept} {S : Prop}
    (hinv : LinkInv (portsIn t.ports) v) (hms : ms.val = v.ms) (hQ : Q q)
    (hat : at_.val < (slotsIn q.slots).length)
    (hlen_at : ((slotsIn q.slots)[at_.val]'hat).len.val ≤ MTU.val)
    (hheld : v.held = heldBefore ++ slotKept ((slotsIn q.slots)[at_.val]'hat) S :: heldAfter)
    (hready : SlotSendReady v ((slotsIn q.slots)[at_.val]'hat))
    (hhop : ((slotsIn q.slots)[at_.val]'hat).held.hop = .Port port next_hop)
    (hsent : ((slotsIn q.slots)[at_.val]'hat).held.sent = sent)
    (hasked : ((slotsIn q.slots)[at_.val]'hat).held.is_asked = b)
    (hallow : b = false → allowFresh = true →
      HopBackedAt (portsIn t.ports) port next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop))
    (hnoLater : b = false → allowFresh = false → sent ≠ 0#usize →
      ∀ u, ((portsIn t.ports)[port.val]?).bind (·.used) = some u →
      ∀ l l1 bytes, linkAdvance u.link ms = ok l →
      linkHeader l { next_hop, bytes, tos := 0#u8 } ≠ ok (.Later, l1))
    (hrun : router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
      t q at_ b allowFresh now ms port next_hop sent = ok (res, t', q')) :
    SendFromCorePost portsIn slotsIn rule LinkInv Q t t' q q' at_ port b allowFresh next_hop sent res v hat heldBefore heldAfter S := by
  generalize hk : (slotOctets ((slotsIn q.slots)[at_.val]'hat)).length - sent.val = k
  induction k using Nat.strong_induction_on generalizing t q sent v with
  | _ k ih =>
    set sl := (slotsIn q.slots)[at_.val]'hat
    have hslot := Queue.slot_spec hSlots q at_ hat
    obtain ⟨octs, hocts, hoctsv0, _⟩ := Effect.Memory.slot_octets_ok sl hlen_at
    have hoctsv : octs.val = slotOctets sl := hoctsv0
    have hoct_len : octs.val.length = octs.length := rfl
    obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun ps => interface_at_mut_frame ps port)
    rw [router.Router.send_from_loop.eq_def, hslot, bind_ok, hocts, bind_ok, hpm, bind_ok] at hrun
    simp only [uncurry_apply_pair] at hrun
    have ret_same : ∀ {r : router.Sent} {t1 : table.Table Ports Routes},
        r = res → t1 = t' → q = q' → r ≠ .Ended .Forwarded →
        SendTableFrame portsIn t t1 → SendRecordDelta (portsIn t.ports) (portsIn t1.ports) [] →
        (r = .Blocked → refusalsAt (portsIn t.ports) port.val < refusalsAt (portsIn t1.ports) port.val) →
        LinkInv (portsIn t1.ports) v →
        (∀ hop, HopBackedAt (portsIn t.ports) port hop → HopBackedAt (portsIn t1.ports) port hop) →
        (b = true ∨ allowFresh = true ∨ sent ≠ 0#usize → r ≠ .Ask) →
        (b = true → r = .Waits → HopBackedAt (portsIn t1.ports) port next_hop) →
        (b = false → r = .Waits → sl.held.is_asked = true → HopBackedAt (portsIn t1.ports) port next_hop) →
        SendFromCorePost portsIn slotsIn rule LinkInv Q t t' q q' at_ port b allowFresh next_hop sent res v hat heldBefore heldAfter S :=
      fun hre hte hqe hnf htf hrd hblk hinv1 hhb hna hbw hfw => by
      subst hre hte hqe
      exact ⟨[], v, htf, hrd, hblk, sendViewFrame_refl v, rfl, Moves.none v, hinv1,
        sendQueueFrame_refl slotsIn at_.val q, hQ, hat, rfl, rfl, by rw [ite_eq_right hnf]; exact hheld,
        hready, hhop, hhb, hna, hbw, hfw, fun _ => rfl⟩
    cases o with
    | none =>
      dsimp only at hrun; simp only [ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
      obtain ⟨_, hlen, hne, heq⟩ := hback none
      have hmeta := Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl)
      have hv_eq : { v with held := v.held } = v := by cases v; rfl
      have hhb_none : ∀ hop, HopBackedAt (portsIn t.ports) port hop →
          HopBackedAt (portsIn (all_back (at_back none))) port hop := fun hop _ u' hu' => by
        rw [heq] at hu'
        cases hp : (portsIn t.ports)[port.val]? with
        | none => rw [hp] at hu'; cases hu'
        | some pt =>
          rw [hp, Option.bind_some] at ho; rw [hp, Option.map_some, Option.bind_some] at hu'
          cases hpu : pt.used with | none => rw [hpu] at hu'; cases hu' | some _ => rw [hpu] at ho; cases ho
      exact ret_same rfl rfl rfl (by intro h; cases h)
        ⟨portsSameOwn_of_onlyMeta hmeta, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (sendRecordDelta_of_onlyMeta hmeta)
        (fun h => by cases h) (hv_eq ▸ hlink.of_meta_and_held hinv (portsLinkEq_of_onlyMeta hmeta) (List.Sublist.refl _))
        hhb_none (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    | some used =>
      dsimp only at hrun; have hget_port := port_getElem?_of_bind_some ho.symm
      obtain ⟨mtu, hmtu, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨piece, hpiece, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨i1, hi1, hrun⟩ := Library.bind_ok_inv hrun; simp only [lift, bind_ok] at hrun
      obtain ⟨l, hadv, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨⟨s1, l1⟩, hhdr, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
      obtain ⟨set, dm, hAt, hdm, hdmv, hmtu68⟩ := hlink.mtu hinv ho.symm hmtu
      have hw_oct : Whole octs.val := hoctsv ▸ hready.whole
      have hfit_oct : (if IsV4 octs.val then headerLength octs.val else 0) + sent.val ≤ octs.length := by
        rw [← hoct_len, hoctsv, ← hsent]; exact hready.sent_fit
      have hpc_spec := cuts_piece_exact octs sent mtu hw_oct hmtu68 hfit_oct
      rw [hpiece, WP.spec_ok] at hpc_spec
      obtain ⟨hhdr_eq, _, hmore_iff, hdata_more, hdata_last⟩ := hpc_spec
      have hhdr_le : piece.header.val ≤ octs.length := by
        by_cases hv4 : IsV4 octs.val
        · have hw4 := hw_oct; simp only [Whole, hv4, ↓reduceIte] at hw4; rw [hhdr_eq]; simp only [hv4, ↓reduceIte]; omega
        · rw [hhdr_eq]; simp [hv4]
      have hdata_le : piece.header.val + piece.data.val ≤ octs.length := by
        cases hm : piece.more with
        | true => have := (hmore_iff.mp hm).2; rw [hdata_more hm]; omega
        | false => rw [hdata_last hm]; omega
      obtain ⟨i1', hi1', hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := piece.header) (y := piece.data) (by have := octs.property; omega))
      obtain rfl := Library.ok_inj (hi1.symm.trans hi1')
      have hi1_le_w : i1.val ≤ 65575 := Nat.le_trans (hi1v ▸ hdata_le) (hoct_len ▸ whole_length_le hw_oct)
      have hi2v : (UScalar.cast .U32 i1 : U32).val = i1.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
      have hk_stage : (slotKept sl S).stage =
          .waits (Packets.addrOctets sl.held.stop) sl.held.found (.Port port next_hop) sent.val b := by
        simp only [slotKept, sl, hhop, hsent, hasked]
      have mk_pw : ∀ (u' : interface.Used (Recorded D)) (l' : PLink),
          u'.link = l' → u'.own = used.own → u'.device_mtu = used.device_mtu →
          PortWriteAt (portsIn t.ports) (portsIn (all_back (at_back (some u')))) port used u' l' :=
        fun u' l' hl hown hmu =>
          ⟨(hback (some u')).2.1, (hback (some u')).2.2.1, by rw [(hback (some u')).2.2.2, hget_port]; rfl, hl, hown, hmu⟩
      have mk_tf : ∀ {u' : interface.Used (Recorded D)} {l' : PLink},
          PortWriteAt (portsIn t.ports) (portsIn (all_back (at_back (some u')))) port used u' l' →
          SendTableFrame portsIn t { t with ports := all_back (at_back (some u')) } := fun hpw =>
        ⟨portsRel_of_write (fun _ => ⟨rfl, rfl⟩) hget_port hpw.1 hpw.2.1 hpw.2.2.1 ⟨hpw.2.2.2.2.1, hpw.2.2.2.2.2⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have mk_hb_mono : ∀ (u' : interface.Used (Recorded D)) (l' : PLink),
          u'.link = l' → (∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l' hop) →
          ∀ hop, HopBackedAt (portsIn t.ports) port hop →
            HopBackedAt (portsIn (all_back (at_back (some u')))) port hop := by
        intro u' l' hl hstep hop hpre u2 hu2
        have hg2 : (portsIn (all_back (at_back (some u'))))[port.val]? = some ⟨some u'⟩ := by
          rw [(hback (some u')).2.2.2, hget_port]; rfl
        rw [hg2, Option.bind_some] at hu2; obtain rfl := Option.some.inj hu2
        rw [hl]; exact hstep hop (hpre used ho.symm)
      cases s1 with
      | Now link =>
        dsimp only at hrun
        obtain ⟨i3, hi3, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨end_, hend, hrun⟩ := Library.bind_ok_inv hrun
        set len := core.cmp.impls.OrdUsize.max end_ link.least
        obtain ⟨⟨o1, tback⟩, htr, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
        have htrInv := recording_transmit_inv driver used.device now len htr
        have hmax_u : 2 ^ 32 - 1 ≤ Usize.max := by
          have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
          have hd : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
          omega
        have hbound := hlink.now_len_bound hinv hms ho.symm hadv hhdr (by rw [hi2v]; omega); rw [hi2v] at hbound
        obtain ⟨i3', hi3', hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := link.len) (y := piece.header) (by omega))
        obtain rfl := Library.ok_inj (hi3.symm.trans hi3')
        obtain ⟨end', hend', hendv⟩ := Library.ok_of_spec (Usize.add_spec (x := i3) (y := piece.data) (by omega))
        obtain rfl := Library.ok_inj (hend.symm.trans hend')
        have hlen_val : len.val = max end_.val link.least.val := core.cmp.impls.OrdUsize.max_val end_ link.least
        have mk_blocked : ∀ (filled : Option (Slice U8)) (l2 : PLink),
            o1.any (len.val ≤ ·.length) = false → linkDeferred l1 ms = ok l2 →
            let u' : interface.Used (Recorded D) :=
              { used with device := tback filled, link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true }
            let t2 := { t with ports := all_back (at_back (some u')) }
            SendTableFrame portsIn t t2 ∧ SendRecordDelta (portsIn t.ports) (portsIn t2.ports) [] ∧
            refusalsAt (portsIn t.ports) port.val < refusalsAt (portsIn t2.ports) port.val ∧ LinkInv (portsIn t2.ports) v ∧
            (∀ hop, HopBackedAt (portsIn t.ports) port hop → HopBackedAt (portsIn t2.ports) port hop) := by
          intro filled l2 hany hdef u' t2; have hpw := mk_pw u' l2 rfl rfl rfl
          obtain ⟨hcame, hwent, _, href⟩ := htrInv filled
          rw [hany] at href; simp only [Bool.false_eq_true, ↓reduceIte] at href
          obtain ⟨hinv_d, hhb_d⟩ := hlink.now_deferred hinv hms ho.symm hadv hhdr hdef hpw
          exact ⟨mk_tf hpw,
            sendRecordDelta_of_write hget_port hpw.2.1 hpw.2.2.1 hcame
              (by rw [framesBy_nil, List.append_nil]; exact hwent) (fun _ _ => rfl) (by dsimp only [u']; omega),
            by dsimp only [t2]; simp only [refusalsAt, hget_port, hpw.2.2.1]; dsimp only [u']; omega,
            hinv_d, mk_hb_mono u' l2 rfl hhb_d⟩
        cases o1 with
        | none =>
          dsimp only at hrun; obtain ⟨l2, hdef, hrun⟩ := Library.bind_ok_inv hrun
          simp only [ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
          obtain ⟨htf, hrd, href, hinv', hhb'⟩ := mk_blocked none l2 rfl hdef
          exact ret_same rfl rfl rfl (by intro h; cases h) htf hrd (fun _ => href) hinv' hhb'
            (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        | some out =>
          dsimp only at hrun
          by_cases hge : Slice.len out >= len
          · rw [ite_eq_left hge] at hrun
            obtain ⟨⟨l2, out1⟩, hwrap, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
            obtain ⟨⟨s2, idx1⟩, hidx1, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
            obtain ⟨s3, hwrite, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨⟨s4, idx2⟩, hidx2, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
            obtain ⟨s5, hfill, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨t2, hsend, hrun⟩ := Library.bind_ok_inv hrun
            have hle_out : len.val ≤ out.length := by
              rw [← Slice.len_val out]; exact (usize_ge_iff (Slice.len out) len).mp hge
            let u' : interface.Used (Recorded D) := { used with device := t2, link := l2 }
            let t3 : table.Table Ports Routes := { t with ports := all_back (at_back (some u')) }
            have hpw := mk_pw u' l2 rfl rfl rfl
            let left : Option Nat := if piece.more then some (sent.val + piece.data.val) else none
            obtain ⟨hout1_len, hframes_fn, hinv1, hhb_w⟩ :=
              hlink.now_wrap (left := left) hinv hms ho.symm hadv hhdr (by omega) hlen_val hle_out hwrap hpw hheld hk_stage
            have hhb1 := mk_hb_mono u' l2 rfl hhb_w
            obtain ⟨s2', idx1', hidx1', hs2len, hidx1_back⟩ :=
              slice_index_mut_range_spec out1 link.len end_ (by omega) (by omega)
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hidx1.symm.trans hidx1')
            have hsmod : sent.val % 8 = 0 := by
              by_cases h0 : 0 < sent.val
              · rw [← hsent]; exact (hready.sent_pos (hsent.symm ▸ h0)).2.2.1
              · have : sent.val = 0 := by omega
                rw [this]
            have hv4_step : IsV4 octs.val →
                pair octs.val 6 % 0x2000 + sent.val / 8 < 0x2000 ∧
                (dm.val < octs.val.length - sent.val →
                  Packets.SentAligned octs.val dm.val (sent.val + ((dm.val - headerLength octs.val) / 8) * 8)) := fun hv4 => by
              have hhl60 : headerLength octs.val ≤ 60 := by unfold headerLength; rw [ite_eq_left hv4]; omega
              obtain ⟨hcho, hsa⟩ := (hready.may_cut_mtu port next_hop set dm hhop hAt hdm).1 (hoctsv ▸ hv4)
              exact Packets.cutsHaveOffsets_step (by omega) hhl60
                (fun hl => by rw [hoctsv]; exact (hcho (by rw [← hoctsv]; exact hl)).2) (by rw [← hsent, hoctsv]; exact hsa)
            have hmay_cut : (0 < sent.val ∨ piece.more = true) →
                IsV4 octs.val ∧ pair octs.val 6 / 0x4000 % 2 = 0 ∧
                sent.val % 8 = 0 ∧ pair octs.val 6 % 0x2000 + sent.val / 8 < 0x2000 := by
              rintro (hpos | hmore)
              · obtain ⟨hv4, _, _, hdf⟩ := hready.sent_pos (hsent.symm ▸ hpos); rw [← hoctsv] at hv4 hdf
                exact ⟨hv4, hdf, hsmod, (hv4_step hv4).1⟩
              · obtain ⟨hv4, hbig⟩ := hmore_iff.mp hmore
                have hdf := ((hready.may_cut_mtu port next_hop set dm hhop hAt hdm).1 (hoctsv ▸ hv4)).1 (by rw [← hoctsv]; omega) |>.1
                rw [← hoctsv] at hdf; exact ⟨hv4, hdf, hsmod, (hv4_step hv4).1⟩
            have hv6_fits : ¬ IsV4 octs.val → sent.val = 0 ∧ octs.length ≤ mtu.val := fun hnv4 => by
              have h6 := (hready.may_cut_mtu port next_hop set dm hhop hAt hdm).2 (hoctsv ▸ hnv4)
              rw [hsent, ← hoctsv] at h6; exact ⟨h6.1, by omega⟩
            have hwr_spec := cuts_piece_write_spec octs sent mtu piece s2 hw_oct hmtu68 hfit_oct hpiece
              (by omega) (fun hv4 => hoctsv ▸ hready.options_framed (hoctsv ▸ hv4)) hmay_cut hv6_fits
            rw [hwrite, WP.spec_ok] at hwr_spec; obtain ⟨hs3_len, hpiece_sem⟩ := hwr_spec
            obtain ⟨s4', idx2', hidx2', hs4len, hidx2_back⟩ :=
              slice_index_mut_range_spec (idx1 s3) end_ len (by omega) (by rw [(hidx1_back s3).2]; omega)
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hidx2.symm.trans hidx2')
            have hs5_val := slice_fill_zero_eq hfill; have hout1_vlen : out1.val.length = out1.length := rfl; have hs3_vlen : s3.val.length = s3.length := rfl
            let f := (idx2 s5).val.take len.val
            have hf_eq : f = out1.val.take link.len.val ++ s3.val ++ List.replicate (len.val - end_.val) 0#u8 := by
              simp only [f, (hidx2_back s5).1, (hidx1_back s3).1, hs5_val, hs4len]
              exact framed_slice_take (by omega) (by omega) (by omega) (by omega) (by rw [List.length_replicate])
            have hframe : v.Frames port.val (octetsOf next_hop) s3.val f := by
              rw [hf_eq]; exact hframes_fn s3.val (by omega)
                ((piece_isV4_iff hw_oct hpiece_sem).trans (hoctsv ▸ hready.hop_family port next_hop hhop))
            let v1 : View R := { v.went (port.val, octetsOf next_hop) with
              held := heldBefore ++ (left.toList.map fun g =>
                { slotKept sl S with stage := .waits (Packets.addrOctets sl.held.stop) sl.held.found (.Port port next_hop) g b }) ++ heldAfter }
            have hmv1 : Moves rule v [.frame port.val f] v1 :=
              moves_of_packet rule hheld (Step.sends hk_stage hready.way hAt hdm
                (by change Piece (slotOctets sl) sent.val dm.val s3.val left; rw [← hoctsv, hdmv]; exact hpiece_sem) hframe)
            have htf1 : SendTableFrame portsIn t t3 := mk_tf hpw
            obtain ⟨hc1, hw1, hf1, hr1⟩ := htrInv (some (idx2 s5))
            obtain ⟨hc2, hw2, hr2⟩ := recording_send_inv driver _ t2 hsend
            have hany_t : (some out).any (len.val ≤ ·.length) = true := by simp [Option.any, hle_out]
            rw [hany_t] at hr1; simp only [↓reduceIte, Nat.add_zero] at hr1
            have hrd1 : SendRecordDelta (portsIn t.ports) (portsIn t3.ports) [.frame port.val f] :=
              sendRecordDelta_of_write hget_port hpw.2.1 hpw.2.2.1 (hc2.trans hc1)
                (by rw [hw2, hw1, hf1, framesBy_singleton_frame, ite_eq_left rfl]; rfl)
                (fun q hne => by rw [framesBy_singleton_frame, ite_eq_right (Ne.symm hne)]) (by dsimp only [u']; omega)
            cases hm : piece.more with
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl, rfl⟩ := hrun
              have hv1_held : v1.held = heldBefore ++ heldAfter := by
                simp only [v1, left, hm, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.append_nil]
              exact ⟨[.frame port.val f], v1, htf1, hrd1, (fun h => by cases h), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                rfl, hmv1, hinv1, sendQueueFrame_refl slotsIn at_.val q, hQ, hat, rfl, rfl,
                by rw [ite_eq_left rfl]; exact hv1_held, slotSendReady_congr_view (v1 := v) (v2 := v1) rfl rfl rfl hready,
                hhop, hhb1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), fun h => by cases h⟩
            | true =>
              simp only [hm, ↓reduceIte] at hrun
              obtain ⟨sent1, hsent1, hrun⟩ := Library.bind_ok_inv hrun
              obtain ⟨q1, hq1, hrun⟩ := Library.bind_ok_inv hrun
              obtain ⟨hv4, hbig⟩ := hmore_iff.mp hm
              have hhl60 : headerLength octs.val ≤ 60 := by unfold headerLength; rw [ite_eq_left hv4]; omega
              have hd_eq := hdata_more hm
              have hhdr_v4 : piece.header.val = headerLength octs.val := by rw [hhdr_eq]; simp [hv4]
              obtain ⟨sent1', hsent1', hsent1v⟩ := Library.ok_of_spec
                (Usize.add_spec (x := sent) (y := piece.data) (by have := octs.property; omega))
              obtain rfl := Library.ok_inj (hsent1.symm.trans hsent1')
              have hQ1 := hhs q q1 sent1 hQ hat hq1
              obtain ⟨q1'', hq1'', hq1_slots, _, _, _, hq1_ah⟩ := Queue.has_sent_spec hSlots q at_ sent1 hat
              obtain rfl := Library.ok_inj (hq1.symm.trans hq1'')
              have hat1 : at_.val < (slotsIn q1.slots).length := by rw [hq1_slots, List.length_set]; exact hat
              have hsl1_eq : (slotsIn q1.slots)[at_.val]'hat1 = { sl with held := { sl.held with sent := sent1 } } := by
                simp only [hq1_slots, List.getElem_set_self (by simpa [List.length_set] using hat), sl]
              have hv1_held : v1.held = heldBefore ++ slotKept ((slotsIn q1.slots)[at_.val]'hat1) S :: heldAfter := by
                rw [hsl1_eq]; simp only [v1, left, hm, ↓reduceIte, Option.toList_some, List.map_singleton,
                  List.append_assoc, List.singleton_append, slotKept, slotOctets, sl, hhop, hasked, ← hsent1v]
              have hready1 : SlotSendReady v1 ((slotsIn q1.slots)[at_.val]'hat1) := by
                rw [hsl1_eq]
                have hoct_eq : slotOctets { sl with held := { sl.held with sent := sent1 } } = octs.val := hoctsv.symm
                obtain ⟨hcho0, hsa0⟩ := (hready.may_cut_mtu port next_hop set dm hhop hAt hdm).1 (hoctsv ▸ hv4)
                have hdf := (hcho0 (by rw [← hoctsv]; omega)).1
                have hsa1 : Packets.SentAligned octs.val dm.val sent1.val := by
                  have hstep := (hv4_step hv4).2 (by rw [hdmv]; exact hbig)
                  rw [hsent1v, hd_eq, hhdr_v4, ← hdmv, show dm.val - headerLength octs.val - (dm.val - headerLength octs.val) % 8 =
                    ((dm.val - headerLength octs.val) / 8) * 8 by omega]; exact hstep
                exact ⟨hready.whole, view_way_congr (v1 := v) (v2 := v1) rfl rfl rfl hready.way, hready.options_framed, hready.hop_family,
                  by dsimp only; rw [hoct_eq]; simp only [hv4, ↓reduceIte]; omega,
                  fun _ => by dsimp only; rw [hoct_eq]; exact ⟨hv4, by omega, by omega, by rwa [← hoctsv] at hdf⟩,
                  fun p ip set' dm' hhop' hAt' hdm' => by
                    rw [hhop] at hhop'; obtain ⟨rfl, rfl⟩ := rules.Hop.Port.inj hhop'
                    have hset' : set' = set := Option.some.inj (Option.some.inj (hAt'.symm.trans hAt)); subst hset'
                    obtain rfl := Library.ok_inj (hdm'.symm.trans hdm)
                    exact ⟨fun _ => ⟨hcho0, by rw [hoct_eq]; exact hsa1⟩, fun hnv4 => absurd (hoct_eq.symm ▸ hv4) hnv4⟩,
                  hready.hop_port_active⟩
              have hoct1_len : (slotOctets ((slotsIn q1.slots)[at_.val]'hat1)).length = octs.val.length := by
                rw [hsl1_eq]; exact congrArg List.length hoctsv.symm
              have hallow1 : b = false → allowFresh = true →
                  HopBackedAt (portsIn t3.ports) port next_hop ∨ ∀ x ∈ v1.held, ¬ x.Asked (port.val, octetsOf next_hop) := by
                intro hbf haf
                rcases hallow hbf haf with hhb0 | hno0
                · exact Or.inl (hhb1 next_hop hhb0)
                · right; intro x hx hxa
                  rw [hv1_held, List.mem_append, List.mem_cons] at hx
                  rcases hx with hpre_m | rfl | hex_m
                  · exact hno0 x (by rw [hheld]; exact List.mem_append_left _ hpre_m) hxa
                  · rcases hxa with ⟨_, _, _, _, hst, _⟩; rw [hsl1_eq] at hst; simp only [slotKept, hasked, hbf] at hst; cases hst
                  · exact hno0 x (by rw [hheld]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hex_m)) hxa
              have hnoLater1 : b = false → allowFresh = false → sent1 ≠ 0#usize →
                  ∀ u, ((portsIn t3.ports)[port.val]?).bind (·.used) = some u →
                  ∀ l_a l_b bytes', linkAdvance u.link ms = ok l_a →
                  linkHeader l_a { next_hop, bytes := bytes', tos := 0#u8 } ≠ ok (.Later, l_b) := by
                intro _ _ _ u hu l_a l_b bytes' hadv_a hhdr_b
                rw [hpw.2.2.1, Option.bind_some] at hu; obtain rfl := Option.some.inj hu
                have h4 : (octetsOf next_hop).length = 4 := (hready.hop_family port next_hop hhop).mp (hoctsv ▸ hv4)
                cases hnh : next_hop with
                | V6 a6 => rw [hnh] at h4; change a6.val.length = 4 at h4; rw [a6.property] at h4; cases h4
                | V4 a4 => rw [hnh] at hhdr hwrap hhdr_b; exact hlink.wrap_v4_no_later hinv hms ho.symm hadv hhdr hwrap hadv_a hhdr_b
              have hsent1_ne0 : sent1 ≠ 0#usize := fun h0 => by have : sent1.val = 0 := congrArg UScalar.val h0; omega
              obtain ⟨sent2, v', htf2, hrd2, hblk2, hvf2, hnh2, hmv2, hinv', hqf2, hQ2, h1, hlen2, hsil2, hv2_held, hready2, hhop2, hhb2, hna2, hbw2, hfw2, _⟩ :=
                ih ((slotOctets ((slotsIn q1.slots)[at_.val]'hat1)).length - sent1.val)
                  (by rw [hoct1_len, ← hk, ← hoctsv]; omega)
                  t3 q1 sent1 v1 hinv1 hms hQ1 hat1 (by rw [hsl1_eq]; exact hlen_at) hv1_held hready1
                  (by rw [hsl1_eq]; exact hhop) (by rw [hsl1_eq]) (by rw [hsl1_eq]; exact hasked) hallow1 hnoLater1 hrun rfl
              have hne_ask : res ≠ .Ask := hna2 (Or.inr (Or.inr hsent1_ne0))
              exact ⟨[.frame port.val f] ++ sent2, v', sendTableFrame_trans htf1 htf2,
                sendRecordDelta_trans hrd1 hrd2, fun hblk => Nat.lt_of_le_of_lt (hrd1.refusals port.val) (hblk2 hblk),
                sendViewFrame_trans (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : SendViewFrame v v1) hvf2,
                by rw [handedOver_append, hnh2]; rfl, moves_trans rule hmv1 hmv2,
                hinv', sendQueueFrame_trans (sendQueueFrame_set_held hat hq1_slots hq1_ah) hqf2, hQ2, h1,
                by rw [hlen2, hsl1_eq], by rw [hsil2, hsl1_eq], hv2_held, hready2, hhop2,
                fun hop h0 => hhb2 hop (hhb1 hop h0), fun _ => hne_ask, hbw2, hfw2, fun h => absurd h hne_ask⟩
          · rw [ite_eq_right hge] at hrun; obtain ⟨l2, hdef, hrun⟩ := Library.bind_ok_inv hrun
            simp only [ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
            have hnot_le : ¬ len.val ≤ out.length := fun hle =>
              hge ((usize_ge_iff (Slice.len out) len).mpr (by rw [Slice.len_val]; exact hle))
            obtain ⟨htf, hrd, href, hinv', hhb'⟩ := mk_blocked (some out) l2 (by simp [Option.any, hnot_le]) hdef
            exact ret_same rfl rfl rfl (by intro h; cases h) htf hrd (fun _ => href) hinv' hhb'
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      | Later =>
        dsimp only at hrun
        have htail_want : ∀ (hbf : b = false)
            (hpre : Link.HopBacked placesMem l1 next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop))
            {l2 : PLink} {b1 : Bool},
            linkWant l1 ms { next_hop, bytes := UScalar.cast .U32 i1, tos := 0#u8 } = ok l2 →
            linkResolving l2 next_hop = ok b1 →
            (if b1 then do
                let q1 ← queue.Queue.is_asked slotRoom q at_
                let t1 := { t with ports := all_back (at_back (some { used with link := l2 })) }
                ok (router.Sent.Waits, t1, q1)
            else
              let t1 := { t with ports := all_back (at_back (some { used with link := l2 })) }
              ok (router.Sent.Ended table.End.Full, t1, q)) = ok (res, t', q') →
            SendFromCorePost portsIn slotsIn rule LinkInv Q t t' q q' at_ port b allowFresh next_hop sent res v hat heldBefore heldAfter S := by
          intro hbf hpre l2 b1 hwant hres hrem
          let u' : interface.Used (Recorded D) := { used with link := l2 }
          let t1 : table.Table Ports Routes := { t with ports := all_back (at_back (some u')) }
          have hpw := mk_pw u' l2 rfl rfl rfl; have htf1 : SendTableFrame portsIn t t1 := mk_tf hpw
          have hrd1 : SendRecordDelta (portsIn t.ports) (portsIn t1.ports) [] :=
            sendRecordDelta_of_write hget_port hpw.2.1 hpw.2.2.1 rfl (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl) (Nat.le_refl _)
          obtain ⟨hlat_t, hlat_f⟩ := hlink.later_want hinv hms ho.symm hadv hhdr hpre hwant hres hpw hheld (hbf ▸ hk_stage)
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrem; obtain ⟨rfl, rfl, rfl⟩ := hrem
            obtain ⟨hinv', hhb'⟩ := hlat_f rfl
            exact ret_same rfl rfl rfl (by intro h; cases h) htf1 hrd1 (fun h => by cases h) hinv' (mk_hb_mono u' l2 rfl hhb')
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          | true =>
            simp only [↓reduceIte] at hrem; obtain ⟨q1, hq1, hrem⟩ := Library.bind_ok_inv hrem
            simp only [ok.injEq, Prod.mk.injEq] at hrem; obtain ⟨rfl, rfl, rfl⟩ := hrem
            have hQ1 := hia q q1 hQ hat hq1
            obtain ⟨q1'', hq1'', hq1_slots, _, _, _, hq1_ah⟩ := Queue.is_asked_spec hSlots q at_ hat
            obtain rfl := Library.ok_inj (hq1.symm.trans hq1'')
            have hat1 : at_.val < (slotsIn q1.slots).length := by rw [hq1_slots, List.length_set]; exact hat
            have hsl1_eq : (slotsIn q1.slots)[at_.val]'hat1 = { sl with held := { sl.held with is_asked := true } } := by
              simp only [hq1_slots, List.getElem_set_self (by simpa [List.length_set] using hat), sl]
            have hqf1 := sendQueueFrame_set_held hat hq1_slots hq1_ah
            obtain ⟨lookupsMid, lookups', hsh, hlooks, hinv', hhb'⟩ := hlat_t rfl
            let vMid : View R := { v with lookups := lookupsMid }
            let v1 : View R := { v with
              lookups := lookups',
              held := heldBefore ++ [{ slotKept sl S with stage := .waits (Packets.addrOctets sl.held.stop) sl.held.found (.Port port next_hop) sent.val true }] ++ heldAfter }
            have hv1_held : v1.held = heldBefore ++ slotKept ((slotsIn q1.slots)[at_.val]'hat1) S :: heldAfter := by
              rw [hsl1_eq]; simp only [v1, List.append_assoc, List.singleton_append, slotKept, slotOctets, sl, hhop, hsent]
            have hmv_sh : Moves rule v [] vMid := moves_of_unawaitedLookupShrink_sf rule (hlink.nodup hinv) hsh
            have hmv_lk : Moves rule vMid [] v1 := moves_of_packet rule (v := vMid) hheld (Step.looks (hbf ▸ hk_stage) (List.mem_singleton.mpr rfl) hlooks)
            have hready_ask : SlotSendReady v1 ((slotsIn q1.slots)[at_.val]'hat1) := by
              rw [hsl1_eq]; have h' := slotSendReady_congr_view (v1 := v) (v2 := v1) rfl rfl rfl hready
              exact ⟨h'.whole, h'.way, h'.options_framed, h'.hop_family, h'.sent_fit, h'.sent_pos, h'.may_cut_mtu, h'.hop_port_active⟩
            have hhb_next : HopBackedAt (portsIn t1.ports) port next_hop := fun u2 hu2 => by
              rw [hpw.2.2.1, Option.bind_some] at hu2; obtain rfl := Option.some.inj hu2; exact Or.inl hres
            exact ⟨[], v1, htf1, hrd1, (fun h => by cases h), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              rfl, moves_trans rule hmv_sh hmv_lk, hinv', hqf1, hQ1, hat1, by rw [hsl1_eq], by rw [hsl1_eq],
              by rw [ite_eq_right (fun h => by cases h)]; exact hv1_held, hready_ask,
              by rw [hsl1_eq]; exact hhop, mk_hb_mono u' l2 rfl hhb', (fun _ h => by cases h),
              (fun _ _ => hhb_next), (fun _ _ _ => hhb_next), fun h => by cases h⟩
        cases hb_case : b with
        | true =>
          simp only [hb_case, ↓reduceIte] at hrun
          obtain ⟨b1, hres, hrun⟩ := Library.bind_ok_inv hrun
          let u' : interface.Used (Recorded D) := { used with link := l1 }
          let t1 : table.Table Ports Routes := { t with ports := all_back (at_back (some u')) }
          have hpw := mk_pw u' l1 rfl rfl rfl; have htf1 : SendTableFrame portsIn t t1 := mk_tf hpw
          have hrd1 : SendRecordDelta (portsIn t.ports) (portsIn t1.ports) [] :=
            sendRecordDelta_of_write hget_port hpw.2.1 hpw.2.2.1 rfl (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl) (Nat.le_refl _)
          obtain ⟨hinv', hhb'⟩ := hlink.later_no_want hinv hms ho.symm hadv hhdr hpw
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
            rw [← hb_case]; exact ret_same rfl rfl rfl (by intro h; cases h) htf1 hrd1 (fun h => by cases h) hinv' (mk_hb_mono u' l1 rfl hhb')
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h _ => by cases h)
          | true =>
            simp only [↓reduceIte] at hrun; obtain ⟨q1, hq1, hrun⟩ := Library.bind_ok_inv hrun
            simp only [ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
            have hQ1 := hia q q1 hQ hat hq1
            obtain ⟨q1'', hq1'', hq1_slots, _, _, _, hq1_ah⟩ := Queue.is_asked_spec hSlots q at_ hat
            obtain rfl := Library.ok_inj (hq1.symm.trans hq1'')
            have hat1 : at_.val < (slotsIn q1.slots).length := by rw [hq1_slots, List.length_set]; exact hat
            have hsl1_eq : (slotsIn q1.slots)[at_.val]'hat1 = sl := by
              simp only [hq1_slots, List.getElem_set_self (by simpa [List.length_set] using hat)]
              exact slot_set_asked_self sl (hasked.trans hb_case)
            have hqf1 := sendQueueFrame_set_held hat hq1_slots hq1_ah
            have hhb_next : HopBackedAt (portsIn t1.ports) port next_hop := fun u2 hu2 => by
              rw [hpw.2.2.1, Option.bind_some] at hu2; obtain rfl := Option.some.inj hu2; exact Or.inl hres
            exact ⟨[], v, htf1, hrd1, (fun h => by cases h), sendViewFrame_refl v, rfl, Moves.none v,
              hinv', hqf1, hQ1, hat1, by rw [hsl1_eq], by rw [hsl1_eq],
              by rw [ite_eq_right (fun h => by cases h), hsl1_eq]; exact hheld, by rw [hsl1_eq]; exact hready,
              by rw [hsl1_eq]; exact hhop, mk_hb_mono u' l1 rfl hhb', (fun _ h => by cases h),
              (fun _ _ => hhb_next), (fun h => by cases h), fun h => by cases h⟩
        | false =>
          simp only [hb_case, Bool.false_eq_true, ↓reduceIte] at hrun
          cases haf : allowFresh with
          | true =>
            simp only [haf, ↓reduceIte] at hrun
            obtain ⟨l2, hwant, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨b1, hres, hrun⟩ := Library.bind_ok_inv hrun
            have hpre : Link.HopBacked placesMem l1 next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop) :=
              (hallow hb_case haf).elim
                (fun hhb0 => Or.inl (hlink.hopBacked_adv_hdr hinv hms ho.symm hadv hhdr next_hop (hhb0 used ho.symm))) Or.inr
            rw [← hb_case, ← haf]; exact htail_want hb_case hpre hwant hres hrun
          | false =>
            simp only [haf, Bool.false_eq_true, ↓reduceIte] at hrun
            by_cases hsent0 : sent = 0#usize
            · rw [ite_eq_left hsent0] at hrun
              obtain ⟨b1, hres1, hrun⟩ := Library.bind_ok_inv hrun
              cases b1 with
              | true =>
                simp only [↓reduceIte] at hrun
                obtain ⟨l2, hwant, hrun⟩ := Library.bind_ok_inv hrun
                obtain ⟨b2, hres2, hrun⟩ := Library.bind_ok_inv hrun
                have hgoal := htail_want hb_case (Or.inl (Or.inl hres1)) hwant hres2 hrun
                rw [hb_case, haf] at hgoal; exact hgoal
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
                let u' : interface.Used (Recorded D) := { used with link := l1 }
                let t1 : table.Table Ports Routes := { t with ports := all_back (at_back (some u')) }
                have hpw := mk_pw u' l1 rfl rfl rfl
                obtain ⟨hinv', hhb'⟩ := hlink.later_no_want hinv hms ho.symm hadv hhdr hpw
                have hgoal := ret_same rfl rfl rfl (by intro h; cases h) (mk_tf hpw)
                  (sendRecordDelta_of_write hget_port hpw.2.1 hpw.2.2.1 rfl (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl) (Nat.le_refl _))
                  (fun h => by cases h) hinv' (mk_hb_mono u' l1 rfl hhb')
                  (fun hor => hor.elim (fun ht => by rw [hb_case] at ht; cases ht)
                    (fun hor2 => hor2.elim (fun ht => by rw [haf] at ht; cases ht) (fun hne => absurd hsent0 hne)))
                  (fun _ h => by cases h) (fun _ h _ => by cases h)
                rw [hb_case, haf] at hgoal; exact hgoal
            · exact False.elim (hnoLater hb_case haf hsent0 used ho.symm l l1 _ hadv hhdr)
      | Never _ =>
        dsimp only at hrun
        have mk_never : ∀ (w : U64), let u' : interface.Used (Recorded D) := { used with link := l1, wake := w }
            let t1 : table.Table Ports Routes := { t with ports := all_back (at_back (some u')) }
            SendTableFrame portsIn t t1 ∧ SendRecordDelta (portsIn t.ports) (portsIn t1.ports) [] ∧
            LinkInv (portsIn t1.ports) v ∧ (∀ hop, HopBackedAt (portsIn t.ports) port hop → HopBackedAt (portsIn t1.ports) port hop) := fun w => by
          intro u' t1; have hpw := mk_pw u' l1 rfl rfl rfl
          obtain ⟨hinv', hhb'⟩ := hlink.never hinv hms ho.symm hadv hhdr hpw
          exact ⟨mk_tf hpw, sendRecordDelta_of_write hget_port hpw.2.1 hpw.2.2.1 rfl (by rw [framesBy_nil, List.append_nil])
            (fun _ _ => rfl) (Nat.le_refl _), hinv', mk_hb_mono u' l1 rfl hhb'⟩
        cases hb_case : b with
        | true =>
          simp only [hb_case, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
          obtain ⟨htf, hrd, hinv', hhb'⟩ := mk_never used.wake
          rw [← hb_case]; exact ret_same rfl rfl rfl (by intro h; cases h) htf hrd (fun h => by cases h) hinv' hhb'
            (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h _ => by cases h)
        | false =>
          simp only [hb_case, Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨i4, _, hrun⟩ := Library.bind_ok_inv hrun
          by_cases hlt : ms < core.num.U64.saturating_add i4 1000#u64
          · rw [ite_eq_left hlt] at hrun; obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
            cases b1 with
            | true =>
              simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
              obtain ⟨htf, hrd, hinv', hhb'⟩ := mk_never (core.num.U64.saturating_add ms 1#u64)
              rw [← hb_case]; exact ret_same rfl rfl rfl (by intro h; cases h) htf hrd (fun h => by cases h) hinv' hhb'
                (fun _ h => by cases h) (fun ht _ => by rw [hb_case] at ht; cases ht) (fun _ _ ha => by rw [hasked, hb_case] at ha; cases ha)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
              obtain ⟨htf, hrd, hinv', hhb'⟩ := mk_never used.wake
              rw [← hb_case]; exact ret_same rfl rfl rfl (by intro h; cases h) htf hrd (fun h => by cases h) hinv' hhb'
                (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h _ => by cases h)
          · rw [ite_eq_right hlt] at hrun; simp only [ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl, rfl⟩ := hrun
            obtain ⟨htf, hrd, hinv', hhb'⟩ := mk_never used.wake
            rw [← hb_case]; exact ret_same rfl rfl rfl (by intro h; cases h) htf hrd (fun h => by cases h) hinv' hhb'
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h _ => by cases h)

omit hPorts hSlots in
private theorem heldOfChain_of_sendQueueFrame {q q' : queue.Queue Slots} {at_ : Nat}
    {silents : Nat → Prop} {xs : List Nat} (hqf : SendQueueFrame slotsIn at_ q q')
    (hnot : at_ ∉ xs) (hlt : ∀ i ∈ xs, i < (slotsIn q.slots).length) :
    heldOfChain (slotsIn q'.slots) silents xs = heldOfChain (slotsIn q.slots) silents xs := by
  unfold heldOfChain; apply List.map_congr_left; intro i hi
  have hi0 := hlt i hi; have hi1 : i < (slotsIn q'.slots).length := hqf.slots_len.symm ▸ hi0
  rw [slotAtKept_of_lt hi1, slotAtKept_of_lt hi0]
  exact slotKept_of_metaEq (hqf.meta_ne i hi1 hi0 (fun heq => hnot (heq ▸ hi)))

/-- Semantic refinement of `router.Router.send_from_loop` to `RouterAccept.Moves`
and `SendRecordDelta`. -/
theorem send_from_loop_moves
    (t t' : table.Table Ports Routes) (q q' : queue.Queue Slots)
    (at_ : Usize) (b allowFresh : Bool) (now : Instant) (ms : U64)
    (port : Usize) (next_hop : fictionet_core.addresses.Address) (sent : Usize)
    (res : router.Sent) (v : View R)
    (hlink : LinkHeaderContract LinkInv port)
    {read : Option Usize} {pre suf free : List Nat} {silents : Nat → Prop} {held_q extra : List Kept}
    (hinv : LinkInv (portsIn t.ports) v) (hms : ms.val = v.ms)
    (hr : QueueViewRel slotsIn q read (pre ++ at_.val :: suf) free silents held_q)
    (hheld : v.held = held_q ++ extra)
    (hat : at_.val < (slotsIn q.slots).length)
    (hready : SlotSendReady v ((slotsIn q.slots)[at_.val]'hat))
    (hhop : ((slotsIn q.slots)[at_.val]'hat).held.hop = .Port port next_hop)
    (hsent : ((slotsIn q.slots)[at_.val]'hat).held.sent = sent)
    (hasked : ((slotsIn q.slots)[at_.val]'hat).held.is_asked = b)
    (hallow : b = false → allowFresh = true →
      HopBackedAt (portsIn t.ports) port next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop))
    (hnoLater : b = false → allowFresh = false → sent ≠ 0#usize →
      ∀ u, ((portsIn t.ports)[port.val]?).bind (·.used) = some u →
      ∀ l l1 bytes, linkAdvance u.link ms = ok l →
      linkHeader l { next_hop, bytes, tos := 0#u8 } ≠ ok (.Later, l1))
    (hrun : router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
      t q at_ b allowFresh now ms port next_hop sent = ok (res, t', q')) :
    SendFromLoopPost portsIn slotsIn rule LinkInv t t' q q' at_ port b allowFresh next_hop res v read pre suf free silents extra := by
  have hsplit : v.held = heldOfChain (slotsIn q.slots) silents pre ++
      slotKept ((slotsIn q.slots)[at_.val]'hat) (silents at_.val) :: (heldOfChain (slotsIn q.slots) silents suf ++ extra) := by
    rw [hheld, hr.held_eq]; unfold heldOfChain
    rw [List.map_append, List.map_cons, slotAtKept_of_lt hat, List.append_assoc, List.cons_append]
  obtain ⟨sentOut, v', htf, hrd, hblk, hvf, hnh, hmv, hinv', hqf, hr', h1, _, _, hv'_held, hready', hhop', hhb, hna, hbw, hfw, _⟩ :=
    send_from_loop_core driver portRoom routeRoom slotRoom hPorts hSlots rule t t' q q' at_ b allowFresh now ms
      port next_hop sent res v hlink
      (fun q0 => QueueViewRel slotsIn q0 read (pre ++ at_.val :: suf) free silents (heldOfChain (slotsIn q0.slots) silents (pre ++ at_.val :: suf)))
      (fun q1 q2 s1 hq1 hat1 hhs1 => let ⟨q2', h2', _, hr2'⟩ := queueViewRel_has_sent hSlots q1 read hq1 at_ s1 hat1
        Library.ok_inj (hhs1.symm.trans h2') ▸ hr2')
      (fun q1 q2 hq1 hat1 hia1 => let ⟨q2', h2', _, hr2'⟩ := queueViewRel_is_asked hSlots q1 read hq1 at_ hat1
        Library.ok_inj (hia1.symm.trans h2') ▸ hr2')
      hinv hms (hr.held_eq ▸ hr) hat (hr.len_le at_.val (by simp) hat) hsplit hready hhop hsent hasked hallow hnoLater hrun
  have hnd := List.nodup_append.mp hr.valid.wait_nodup
  have hpre_eq := heldOfChain_of_sendQueueFrame (silents := silents) hqf (fun hm => hnd.2.2 at_.val hm at_.val (List.mem_cons_self ..) rfl)
    (fun i hi => Queue.chain_lt hr.valid.wait_chain i (List.mem_append_left _ hi))
  have hsuf_eq := heldOfChain_of_sendQueueFrame (silents := silents) hqf (List.nodup_cons.mp hnd.2.1).1
    (fun i hi => Queue.chain_lt hr.valid.wait_chain i (List.mem_append_right _ (List.mem_cons_of_mem _ hi)))
  refine ⟨sentOut, v', htf, hrd, hblk, hvf, hnh, hmv, hinv', hqf, hr', ?_,
    fun _ => hready', fun _ => hhop', hhb, fun h => hna (h.imp id Or.inl), hbw, fun _ => hfw⟩
  rw [hv'_held]; split
  · simp only [heldOfChain, List.map_append, List.append_assoc] at hpre_eq hsuf_eq ⊢; rw [hpre_eq, hsuf_eq]
  · simp only [heldOfChain, List.map_append, List.map_cons, slotAtKept_of_lt h1, List.append_assoc, List.cons_append] at hpre_eq hsuf_eq ⊢
    rw [hpre_eq, hsuf_eq]

/-- Semantic refinement of `router.Router.send_from` to `RouterAccept.Moves`
and `SendRecordDelta`. -/
theorem send_from_moves
    (s s' : router.Router Ports Routes Slots R) (at_ : Usize) (allowFresh : Bool) (res : router.Sent) (v : View R)
    {pre suf free : List Nat} {silents : Nat → Prop} {held_q extra : List Kept}
    (hinv : LinkInv (portsIn s.table.ports) v) (hnow : s.table.now = v.now)
    (hr : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ at_.val :: suf) free silents held_q)
    (hheld : v.held = held_q ++ extra)
    (hat : at_.val < (slotsIn s.queue.slots).length)
    (hlink : ∀ port ip, ((slotsIn s.queue.slots)[at_.val]'hat).held.hop = .Port port ip →
      LinkHeaderContract LinkInv port)
    (hready : SlotSendReady v ((slotsIn s.queue.slots)[at_.val]'hat))
    (hallow : ∀ port ip, ((slotsIn s.queue.slots)[at_.val]'hat).held.hop = .Port port ip →
      ((slotsIn s.queue.slots)[at_.val]'hat).held.is_asked = false → allowFresh = true →
      HopBackedAt (portsIn s.table.ports) port ip ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf ip))
    (hnoLater : ∀ port ip, ((slotsIn s.queue.slots)[at_.val]'hat).held.hop = .Port port ip →
      ((slotsIn s.queue.slots)[at_.val]'hat).held.is_asked = false → allowFresh = false →
      ((slotsIn s.queue.slots)[at_.val]'hat).held.sent = 0#usize)
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver)
      s at_ ((slotsIn s.queue.slots)[at_.val]'hat).held allowFresh = ok (res, s')) :
    ∃ (sentOut : List Sent) (v' : View R),
      SendTableFrame portsIn s.table s'.table ∧
      s'.rule = s.rule ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
      SendRecordDelta (portsIn s.table.ports) (portsIn s'.table.ports) sentOut ∧
      (∀ port ip, ((slotsIn s.queue.slots)[at_.val]'hat).held.hop = .Port port ip →
        res = .Blocked → refusalsAt (portsIn s.table.ports) port.val < refusalsAt (portsIn s'.table.ports) port.val) ∧
      SendViewFrame v v' ∧ handedOver sentOut = [] ∧ Moves rule v sentOut v' ∧ LinkInv (portsIn s'.table.ports) v' ∧
      SendQueueFrame slotsIn at_.val s.queue s'.queue ∧
      QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ at_.val :: suf) free silents
        (heldOfChain (slotsIn s'.queue.slots) silents (pre ++ at_.val :: suf)) ∧
      v'.held = (if res = .Ended .Forwarded then heldOfChain (slotsIn s'.queue.slots) silents (pre ++ suf)
        else heldOfChain (slotsIn s'.queue.slots) silents (pre ++ at_.val :: suf)) ++ extra ∧
      (∀ h1 : at_.val < (slotsIn s'.queue.slots).length, SlotSendReady v' ((slotsIn s'.queue.slots)[at_.val]'h1)) ∧
      (∀ port ip, ((slotsIn s.queue.slots)[at_.val]'hat).held.hop = .Port port ip →
        (∀ h1 : at_.val < (slotsIn s'.queue.slots).length, ((slotsIn s'.queue.slots)[at_.val]'h1).held.hop = .Port port ip) ∧
        (∀ hop, HopBackedAt (portsIn s.table.ports) port hop → HopBackedAt (portsIn s'.table.ports) port hop) ∧
        (((slotsIn s.queue.slots)[at_.val]'hat).held.is_asked = true ∨ allowFresh = true → res ≠ .Ask) ∧
        (((slotsIn s.queue.slots)[at_.val]'hat).held.is_asked = true → res = .Waits →
          HopBackedAt (portsIn s'.table.ports) port ip) ∧
        (∀ h1 : at_.val < (slotsIn s'.queue.slots).length,
          ((slotsIn s.queue.slots)[at_.val]'hat).held.is_asked = false → res = .Waits →
          ((slotsIn s'.queue.slots)[at_.val]'h1).held.is_asked = true →
          HopBackedAt (portsIn s'.table.ports) port ip)) := by
  obtain ⟨ms, hms_ok, hms_eq⟩ := Ways.now_ms_eq_view_ms portRoom routeRoom s.table v hnow
  unfold router.Router.send_from at hrun; rw [hms_ok, bind_ok] at hrun
  cases hhop : ((slotsIn s.queue.slots)[at_.val]'hat).held.hop with
  | Host =>
    simp only [hhop, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨[], v, sendTableFrame_refl portsIn s.table, rfl, rfl, rfl, sendRecordDelta_refl _,
      (fun _ _ h => by cases h), sendViewFrame_refl v, rfl, Moves.none v, hinv,
      sendQueueFrame_refl slotsIn at_.val s.queue, hr.held_eq ▸ hr,
      by rw [ite_eq_right (fun h => by cases h), ← hr.held_eq]; exact hheld, fun _ => hready,
      fun _ _ h => by cases h⟩
  | Port port ip =>
    simp only [hhop] at hrun
    obtain ⟨⟨res', t', q'⟩, hloop, hrun⟩ := Library.bind_ok_inv hrun
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨sentOut, v', htf, hrd, hblk, hvf, hnh, hmv, hinv', hqf, hr', hv_held, hready', hhop', hhb, hna, hbw, hfw⟩ :=
      send_from_loop_moves driver portRoom routeRoom slotRoom hPorts hSlots rule
        s.table t' s.queue q' at_ _ allowFresh s.table.now ms port ip _ _ v (hlink port ip hhop) hinv hms_eq hr hheld hat hready hhop rfl rfl
        (hallow port ip hhop) (fun hbf haf hne => absurd (hnoLater port ip hhop hbf haf) hne) hloop
    exact ⟨sentOut, v', htf, rfl, rfl, rfl, hrd,
      (fun _ _ hhop' hb => by cases hhop'; exact hblk hb),
      hvf, hnh, hmv, hinv', hqf, hr', hv_held, hready',
      fun p' ip' hhop' => by cases hhop'; exact ⟨hhop', hhb, hna, hbw, hfw⟩⟩

omit driver portRoom routeRoom slotRoom hPorts hSlots rule in
private theorem hopBackedAt_of_onlyMeta {ps ps' : List (interface.Port (Recorded D))} {port : Usize}
    (hm : Table.PortsOnlyMeta ps ps') {hop : fictionet_core.addresses.Address}
    (h : HopBackedAt ps port hop) : HopBackedAt ps' port hop := fun u' hu' => by
  have hp := hm.2 port.val
  cases h1 : ps[port.val]? <;> cases h2 : ps'[port.val]? <;> simp only [h1, h2] at hp hu'
  · cases hu'
  · cases hp
  · cases hp
  · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
    cases o1 <;> cases o2 <;> simp only [Option.bind_some] at hp hu'
    · cases hu'
    · cases hp
    · cases hp
    · rename_i x1 x2; obtain rfl := Option.some.inj hu'
      rw [hp.2.1]; exact h x1 (by rw [h1]; rfl)

/-- Semantic refinement of `router.Router.send_waiting_for_loop` to
`RouterAccept.Moves`, `SendRecordDelta`, and `AskedSlotsBacked`. -/
theorem send_waiting_for_loop_moves (port : Usize) (asked : Bool) (hlink : LinkHeaderContract LinkInv port) :
    ∀ (k : Nat) (next : Option queue.Place) (s after : router.Router Ports Routes Slots R)
      (steps : Usize) (bOut : Bool) (v : View R) (pre suf free : List Nat) (silents : Nat → Prop)
      (held_q extra : List Kept),
      suf.length = k → steps.val + suf.length < (slotsIn s.queue.slots).length →
      LinkInv (portsIn s.table.ports) v → s.table.now = v.now →
      QueueViewRel slotsIn s.queue s.read_by_net (pre ++ suf) free silents held_q →
      v.held = held_q ++ extra →
      WalkCursor (slotsIn s.queue.slots) pre suf next →
      AllSlotsReady v (slotsIn s.queue.slots) (pre ++ suf) →
      (asked = true → AskedSlotsBacked (portsIn s.table.ports) (slotsIn s.queue.slots) pre port) →
      (asked = false → AskedSlotsBacked (portsIn s.table.ports) (slotsIn s.queue.slots) (pre ++ suf) port ∧
        ∀ x ∈ extra, ∀ a, ¬ x.Asked a) →
      router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule (recording driver)
        next s port asked steps = ok (bOut, after) →
      SendWaitingForPost portsIn slotsIn rule LinkInv port asked bOut s after v silents extra := by
  intro k; induction k with
  | zero =>
    intro next s after steps bOut v pre suf free silents held_q extra hk _ hinv _ hr hheld hw hready hbT _ hrun
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk; subst hsuf
    cases hw with
    | done =>
      rw [router.Router.send_waiting_for_loop.eq_def] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
      exact ⟨[], v, pre ++ [], free, held_q, sendRouterFrame_refl portsIn slotsIn s, sendRecordDelta_refl _,
        sendViewFrame_refl v, rfl, Moves.none v, hinv, hr, hheld, hready,
        fun ht _ => by simpa only [List.append_nil] using hbT ht⟩
  | succ k ih =>
    intro next s after steps bOut v pre suf free silents held_q extra hk hbound hinv hnow hr hheld hw hready hbT hbF hrun
    cases suf with
    | nil => cases hk
    | cons a suf' =>
      obtain ⟨place, rfl⟩ : ∃ p, next = some p := by cases hw <;> exact ⟨_, rfl⟩
      obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
      rw [router.Router.send_waiting_for_loop.eq_def] at hrun; dsimp only at hrun
      obtain ⟨n, hlenQ, hnv⟩ := Queue.len_spec hSlots s.queue; rw [hlenQ, bind_ok] at hrun
      have hlt : steps < n := by simp only [List.length_cons] at hbound; scalar_tac
      rw [ite_eq_left hlt] at hrun
      obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
      have hat := Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
      have hslot := Queue.slot_spec hSlots s.queue place.at hat
      rw [hsteps1, bind_ok, hslot, bind_ok] at hrun
      have hassoc : pre ++ place.at.val :: suf' = (pre ++ [place.at.val]) ++ suf' := by
        simp only [List.append_assoc, List.singleton_append]
      have hbound1 : steps1.val + suf'.length < (slotsIn s.queue.slots).length := by
        simp only [List.length_cons] at hbound; omega
      by_cases hneq : (((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked != asked) = true
      · rw [ite_eq_left hneq] at hrun
        obtain ⟨next1, haft, hw1⟩ := walkCursor_after hSlots s.queue s.read_by_net hr.valid hw
        rw [haft, bind_ok] at hrun
        have hbT1 : asked = true → AskedSlotsBacked (portsIn s.table.ports) (slotsIn s.queue.slots) (pre ++ [place.at.val]) port := by
          intro ht i hi hilt hask ip hhop; simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with hm | rfl
          · exact hbT ht i hm hilt hask ip hhop
          · rw [hask, ht] at hneq; cases hneq
        exact ih next1 s after steps1 bOut v (pre ++ [place.at.val]) suf' free silents held_q extra
          (by simpa only [List.length_cons, Nat.succ.injEq] using hk) hbound1 hinv hnow (hassoc ▸ hr) hheld hw1 (hassoc ▸ hready)
          hbT1 (fun hf => ⟨hassoc ▸ (hbF hf).1, (hbF hf).2⟩) hrun
      · rw [ite_eq_right hneq] at hrun
        have ha_eq : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked = asked := by
          cases ha : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked <;> cases asked <;>
            first | rfl | (rw [ha] at hneq; exact absurd rfl hneq)
        obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨next1, haft, hw1⟩ := walkCursor_after hSlots s.queue s.read_by_net hr.valid hw
          rw [haft, bind_ok] at hrun
          have hbT1 : asked = true → AskedSlotsBacked (portsIn s.table.ports) (slotsIn s.queue.slots) (pre ++ [place.at.val]) port := by
            intro ht i hi hilt hask ip hhop; simp only [List.mem_append, List.mem_singleton] at hi
            rcases hi with hm | rfl
            · exact hbT ht i hm hilt hask ip hhop
            · rw [hhop, Effect.Router.leaves_by_ok] at hb; dsimp only at hb; rw [decide_eq_true rfl] at hb; cases Library.ok_inj hb
          exact ih next1 s after steps1 bOut v (pre ++ [place.at.val]) suf' free silents held_q extra
            (by simpa only [List.length_cons, Nat.succ.injEq] using hk) hbound1 hinv hnow (hassoc ▸ hr) hheld hw1 (hassoc ▸ hready)
            hbT1 (fun hf => ⟨hassoc ▸ (hbF hf).1, (hbF hf).2⟩) hrun
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨⟨res, s1⟩, hsf, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
          have hport_eq : ∀ p ip, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop = .Port p ip → p = port := fun p ip hhop => by
            rw [hhop, Effect.Router.leaves_by_ok] at hb; exact of_decide_eq_true (Library.ok_inj hb)
          have hlink_slot : ∀ p ip, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop = .Port p ip →
              LinkHeaderContract LinkInv p := fun p ip hhop => (hport_eq p ip hhop) ▸ hlink
          have hallow_slot : ∀ p ip, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop = .Port p ip →
              ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked = false → (!asked) = true →
              HopBackedAt (portsIn s.table.ports) p ip ∨ ∀ x ∈ v.held, ¬ x.Asked (p.val, octetsOf ip) := by
            intro p ip hhop haskf hna; obtain rfl := hport_eq p ip hhop
            have haf : asked = false := by cases asked with | false => rfl | true => cases hna
            exact hopBackedAt_of_askedSlotsBacked (hr.held_eq ▸ hheld) (fun i hi => Queue.chain_lt hr.valid.wait_chain i hi)
              (hbF haf).1 (hbF haf).2 ip
          have hnoLater_slot : ∀ p ip, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop = .Port p ip →
              ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked = false → (!asked) = false →
              ((slotsIn s.queue.slots)[place.at.val]'hat).held.sent = 0#usize := by
            intro _ _ _ haskf hna; rw [ha_eq] at haskf; rw [haskf] at hna; cases hna
          obtain ⟨sent1, v1, htf1, hrule1, hlent1, hrb1, hrd1, _, hvf1, hnh1, hmv1, hinv1, hqf1, hr1, hv1_held, hready1_at, hhb_slot⟩ :=
            send_from_moves driver portRoom routeRoom slotRoom hPorts hSlots rule
              s s1 place.at (!asked) res v hinv hnow hr hheld hat hlink_slot (hready place.at.val (by simp) hat)
              hallow_slot hnoLater_slot hsf
          have hhop_ex : ∃ ip, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop = .Port port ip := by
            cases hh : ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop with
            | Host => rw [hh] at hb; unfold router.leaves_by at hb; cases Library.ok_inj hb
            | Port p ip => exact ⟨ip, by rw [hport_eq p ip hh]⟩
          obtain ⟨ip0, hhop0⟩ := hhop_ex
          obtain ⟨hhop1_at, hhb1_mono, hna1, hbw1, hfw1⟩ := hhb_slot port ip0 hhop0
          have hrf1 : SendRouterFrame portsIn slotsIn s s1 :=
            ⟨htf1, hrule1, hlent1, hrb1, hqf1.at_hand, hqf1.slots_len, fun h1 h0 => by
              have hne_ah : s.queue.at_hand.val ≠ place.at.val := fun eq => hr.valid.at_hand_not_wait (by simp [eq])
              simpa only [hqf1.at_hand] using hqf1.meta_ne s.queue.at_hand.val (by simpa only [hqf1.at_hand] using h1) h0 hne_ah⟩
          have hw1 := walkCursor_of_next_eq hqf1.slots_len hqf1.next_eq hw
          have hready1 : AllSlotsReady v1 (slotsIn s1.queue.slots) (pre ++ place.at.val :: suf') := fun i hi hilt => by
            by_cases heq : i = place.at.val
            · subst heq; exact hready1_at hilt
            · exact slotSendReady_of_metaEq (hqf1.meta_ne i hilt (hqf1.slots_len ▸ hilt) heq)
                (slotSendReady_congr_view hvf1.ports.symm hvf1.routes.symm hvf1.now.symm (hready i hi (hqf1.slots_len ▸ hilt)))
          have hnd_split := List.nodup_append.mp hr.valid.wait_nodup
          cases res with
          | Blocked =>
            dsimp only at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
            rw [ite_eq_right (fun h => by cases h)] at hv1_held
            exact ⟨sent1, v1, pre ++ place.at.val :: suf', free, _, hrf1, hrd1, hvf1, hnh1, hmv1, hinv1,
              hr1, hv1_held, hready1, fun _ h => by cases h⟩
          | Ask =>
            exact absurd rfl (hna1 (by rw [ha_eq]; cases asked <;> simp))
          | Waits =>
            dsimp only at hrun
            obtain ⟨next1, haft, hw2⟩ := walkCursor_after hSlots s1.queue s1.read_by_net hr1.valid hw1
            rw [haft, bind_ok] at hrun
            rw [ite_eq_right (fun h => by cases h)] at hv1_held
            have hbT1 : asked = true → AskedSlotsBacked (portsIn s1.table.ports) (slotsIn s1.queue.slots) (pre ++ [place.at.val]) port := by
              intro ht i hi hilt hask ip hhop; simp only [List.mem_append, List.mem_singleton] at hi
              rcases hi with hm | rfl
              · have hi0 : i < (slotsIn s.queue.slots).length := hqf1.slots_len ▸ hilt
                have hine : i ≠ place.at.val := fun eq => hnd_split.2.2 i hm place.at.val (List.mem_cons_self ..) eq
                have hme := hqf1.meta_ne i hilt hi0 hine
                exact hhb1_mono ip (hbT ht i hm hi0 (hme.held ▸ hask) ip (hme.held ▸ hhop))
              · rw [hhop1_at hilt] at hhop; obtain ⟨_, rfl⟩ := rules.Hop.Port.inj hhop
                exact hbw1 (ha_eq.trans ht) rfl
            have hbF1 : asked = false → AskedSlotsBacked (portsIn s1.table.ports) (slotsIn s1.queue.slots) ((pre ++ [place.at.val]) ++ suf') port ∧
                ∀ x ∈ extra, ∀ a, ¬ x.Asked a := by
              intro hf; refine ⟨fun i hi hilt hask ip hhop => ?_, (hbF hf).2⟩
              by_cases heq : i = place.at.val
              · subst heq; rw [hhop1_at hilt] at hhop; obtain ⟨_, rfl⟩ := rules.Hop.Port.inj hhop
                exact hfw1 hilt (ha_eq.trans hf) rfl hask
              · have hi0 : i < (slotsIn s.queue.slots).length := hqf1.slots_len ▸ hilt
                have hme := hqf1.meta_ne i hilt hi0 heq
                exact hhb1_mono ip ((hbF hf).1 i (hassoc ▸ hi) hi0 (hme.held ▸ hask) ip (hme.held ▸ hhop))
            obtain ⟨sent2, v', waiting', free', held_q', hrf2, hrd2, hvf2, hnh2, hmv2, hinv', hr', hv'_held, hready', hbOut⟩ :=
              ih next1 s1 after steps1 bOut v1 (pre ++ [place.at.val]) suf' free silents _ extra
                (by simpa only [List.length_cons, Nat.succ.injEq] using hk) (hqf1.slots_len.symm ▸ hbound1)
                hinv1 (htf1.now.trans (hnow.trans hvf1.now.symm)) (hassoc ▸ hr1) (hassoc ▸ hv1_held) hw2 (hassoc ▸ hready1)
                hbT1 hbF1 hrun
            exact ⟨sent1 ++ sent2, v', waiting', free', held_q', sendRouterFrame_trans hrf1 hrf2,
              sendRecordDelta_trans hrd1 hrd2, sendViewFrame_trans hvf1 hvf2,
              by rw [handedOver_append, hnh1, hnh2]; rfl, moves_trans rule hmv1 hmv2, hinv', hr', hv'_held, hready', hbOut⟩
          | Ended end_ =>
            dsimp only at hrun
            obtain ⟨⟨next1, s2⟩, hdf, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
            obtain ⟨hf2, hmeta2, hsplit2, hr2, hw2⟩ :=
              drop_for_meta driver portRoom routeRoom slotRoom hPorts hSlots rule s1 s2 place end_ hr1 hw1 hdf
            have hne_rem : ∀ i ∈ pre ++ suf', i ≠ place.at.val := fun i hi eq => by
              subst eq; simp only [List.mem_append] at hi
              rcases hi with hp | hs
              · exact hnd_split.2.2 place.at.val hp place.at.val (List.mem_cons_self ..) rfl
              · exact (List.nodup_cons.mp hnd_split.2.1).1 hs
            have hstep_v2 : ∃ v2 : View R, SendViewFrame v1 v2 ∧ Moves rule v1 [] v2 ∧
                LinkInv (portsIn s2.table.ports) v2 ∧
                v2.held = (heldOfChain (slotsIn s1.queue.slots) silents pre ++
                  heldOfChain (slotsIn s1.queue.slots) silents suf') ++ extra := by
              by_cases hfwd : end_ = .Forwarded
              · subst hfwd; have hv_eq : { v1 with held := v1.held } = v1 := by cases v1; rfl
                rw [ite_eq_left rfl] at hv1_held
                exact ⟨v1, sendViewFrame_refl v1, Moves.none v1,
                  hv_eq ▸ hlink.of_meta_and_held hinv1 (portsLinkEq_of_onlyMeta hf2.ports_meta) (List.Sublist.refl _),
                  by simpa only [heldOfChain, List.map_append] using hv1_held⟩
              · have hvh : v1.held = heldOfChain (slotsIn s1.queue.slots) silents pre ++
                    slotAtKept (slotsIn s1.queue.slots) silents place.at.val ::
                    (heldOfChain (slotsIn s1.queue.slots) silents suf' ++ extra) := by
                  rw [hv1_held, ite_eq_right (fun h => by cases h; exact hfwd rfl), hsplit2, List.append_assoc, List.cons_append]
                let hrem := (heldOfChain (slotsIn s1.queue.slots) silents pre ++
                  heldOfChain (slotsIn s1.queue.slots) silents suf') ++ extra
                exact ⟨{ v1 with held := hrem },
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                  by simpa only [hrem, List.append_assoc] using moves_drop_packet rule hvh,
                  hlink.of_meta_and_held hinv1 (portsLinkEq_of_onlyMeta hf2.ports_meta)
                    (by rw [hvh]; simpa only [hrem, List.append_assoc] using List.Sublist.append_left (List.sublist_cons_self _ _) _), rfl⟩
            obtain ⟨v2, hvf_d, hmv_d, hinv2, hv2_held⟩ := hstep_v2
            have hready2 : AllSlotsReady v2 (slotsIn s2.queue.slots) (pre ++ suf') := fun i hi hilt =>
              slotSendReady_of_metaEq (hmeta2 i hilt (hf2.slots_len ▸ hilt) (hne_rem i hi))
                (slotSendReady_congr_view hvf_d.ports.symm hvf_d.routes.symm hvf_d.now.symm
                  (hready1 i (by rw [List.mem_append] at hi ⊢; exact hi.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)))
                    (hf2.slots_len ▸ hilt)))
            have hslot_step : ∀ i ∈ pre ++ suf', ∀ (hi2 : i < (slotsIn s2.queue.slots).length) (hi0 : i < (slotsIn s.queue.slots).length),
                SlotMetaEq ((slotsIn s.queue.slots)[i]'hi0) ((slotsIn s2.queue.slots)[i]'hi2) := fun i hi hi2 hi0 =>
              slotMetaEq_trans (hqf1.meta_ne i (hf2.slots_len ▸ hi2) hi0 (hne_rem i hi))
                (hmeta2 i hi2 (hf2.slots_len ▸ hi2) (hne_rem i hi))
            have hbT2 : asked = true → AskedSlotsBacked (portsIn s2.table.ports) (slotsIn s2.queue.slots) pre port := by
              intro ht i hi hi2 hask ip hhop
              have hi0 : i < (slotsIn s.queue.slots).length := hqf1.slots_len ▸ hf2.slots_len ▸ hi2
              have hme := hslot_step i (List.mem_append_left _ hi) hi2 hi0
              exact hopBackedAt_of_onlyMeta hf2.ports_meta (hhb1_mono ip (hbT ht i hi hi0 (hme.held ▸ hask) ip (hme.held ▸ hhop)))
            have hbF2 : asked = false → AskedSlotsBacked (portsIn s2.table.ports) (slotsIn s2.queue.slots) (pre ++ suf') port ∧
                ∀ x ∈ extra, ∀ a, ¬ x.Asked a := by
              intro hf; refine ⟨fun i hi hi2 hask ip hhop => ?_, (hbF hf).2⟩
              have hi0 : i < (slotsIn s.queue.slots).length := hqf1.slots_len ▸ hf2.slots_len ▸ hi2
              have hme := hslot_step i hi hi2 hi0
              have hm0 : i ∈ pre ++ place.at.val :: suf' := by
                simp only [List.mem_append] at hi ⊢; exact hi.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
              exact hopBackedAt_of_onlyMeta hf2.ports_meta (hhb1_mono ip ((hbF hf).1 i hm0 hi0 (hme.held ▸ hask) ip (hme.held ▸ hhop)))
            obtain ⟨sent2, v', waiting', free', held_q', hrf3, hrd3, hvf3, hnh3, hmv3, hinv', hr', hv'_held, hready', hbOut⟩ :=
              ih next1 s2 after steps1 bOut v2 pre suf' (place.at.val :: free) silents _ extra
                (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
                (by rw [hf2.slots_len, hqf1.slots_len]; exact hbound1) hinv2
                (hf2.now.trans (htf1.now.trans (hnow.trans (hvf1.now.symm.trans hvf_d.now.symm))))
                hr2 hv2_held hw2 hready2 hbT2 hbF2 hrun
            exact ⟨sent1 ++ [] ++ sent2, v', waiting', free', held_q',
              sendRouterFrame_trans (sendRouterFrame_trans hrf1 (sendRouterFrame_of_drop hf2)) hrf3,
              sendRecordDelta_trans (sendRecordDelta_trans hrd1 (sendRecordDelta_of_onlyMeta hf2.ports_meta)) hrd3,
              sendViewFrame_trans (sendViewFrame_trans hvf1 hvf_d) hvf3,
              by rw [handedOver_append, handedOver_append, hnh1, hnh3]; rfl,
              moves_trans rule (moves_trans rule hmv1 hmv_d) hmv3, hinv', hr', hv'_held, hready', hbOut⟩

/-- Semantic refinement of `router.Router.send_waiting_for` to `RouterAccept.Moves`,
`SendRecordDelta`, and `AskedSlotsBacked`. -/
theorem send_waiting_for_moves
    (s after : router.Router Ports Routes Slots R) (port : Usize) (asked bOut : Bool) (v : View R)
    (hlink : LinkHeaderContract LinkInv port)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q extra : List Kept}
    (hinv : LinkInv (portsIn s.table.ports) v) (hnow : s.table.now = v.now)
    (hr : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hheld : v.held = held_q ++ extra)
    (hready : AllSlotsReady v (slotsIn s.queue.slots) waiting)
    (hbF : asked = false → AskedSlotsBacked (portsIn s.table.ports) (slotsIn s.queue.slots) waiting port ∧
      ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) s port asked = ok (bOut, after)) :
    SendWaitingForPost portsIn slotsIn rule LinkInv port asked bOut s after v silents extra := by
  obtain ⟨first, hfirst, hwc⟩ := walkCursor_first hSlots s.queue s.read_by_net hr.valid
  unfold router.Router.send_waiting_for at hrun; rw [hfirst, bind_ok] at hrun
  exact send_waiting_for_loop_moves driver portRoom routeRoom slotRoom hPorts hSlots rule port asked hlink
    waiting.length first s after 0#usize bOut v [] waiting free silents held_q extra
    rfl (by show (0#usize).val + waiting.length < _; rw [show (0#usize).val = 0 from rfl, Nat.zero_add]; exact hr.valid.waiting_length_lt) hinv hnow hr hheld hwc hready
    (fun _ _ h => by cases h) hbF hrun

/-- Semantic refinement of `router.Router.send_waiting` to `RouterAccept.Moves`
and `SendRecordDelta`. -/
theorem send_waiting_moves
    (s after : router.Router Ports Routes Slots R) (port : Usize) (v : View R)
    (hlink : LinkHeaderContract LinkInv port)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q extra : List Kept}
    (hinv : LinkInv (portsIn s.table.ports) v) (hnow : s.table.now = v.now)
    (hr : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hheld : v.held = held_q ++ extra)
    (hready : AllSlotsReady v (slotsIn s.queue.slots) waiting)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    SendWaitingPost portsIn slotsIn rule LinkInv s after v silents extra := by
  obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  unfold router.Router.send_waiting at hrun; simp only [hpm, bind_ok, uncurry_apply_pair] at hrun
  have hfinish : ∀ t0 : table.Table Ports Routes,
      SendTableFrame portsIn s.table t0 → SendRecordDelta (portsIn s.table.ports) (portsIn t0.ports) [] →
      LinkInv (portsIn t0.ports) v →
      (do
        let (b, s1) ← router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver)
          { s with table := t0 } port true
        if b then
          let (_, s2) ← router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver)
            s1 port false
          ok s2
        else ok s1) = ok after →
      SendWaitingPost portsIn slotsIn rule LinkInv s after v silents extra := by
    intro t0 htf0 hrd0 hinv0 htwo
    have hrf0 : SendRouterFrame portsIn slotsIn s { s with table := t0 } :=
      ⟨htf0, rfl, rfl, rfl, rfl, rfl, fun _ _ => slotMetaEq_refl _⟩
    obtain ⟨⟨b1, s1⟩, hswf1, hrest⟩ := Library.bind_ok_inv htwo; simp only [uncurry_apply_pair] at hrest
    obtain ⟨sent1, v1, w1, f1, hq1, hrf1, hrd1, hvf1, hnh1, hmv1, hinv1, hr1, hv1_held, hready1, hb1⟩ :=
      send_waiting_for_moves driver portRoom routeRoom slotRoom hPorts hSlots rule
        { s with table := t0 } s1 port true b1 v hlink hinv0 (htf0.now.trans hnow) hr hheld hready
        (fun h => by cases h) hswf1
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest; obtain rfl := Library.ok_inj hrest
      exact ⟨sent1, v1, w1, f1, hq1, sendRouterFrame_trans hrf0 hrf1, by simpa only [List.nil_append] using sendRecordDelta_trans hrd0 hrd1, hvf1, hnh1, hmv1, hinv1, hr1, hv1_held, hready1⟩
    | true =>
      simp only [↓reduceIte] at hrest
      obtain ⟨⟨b2, s2⟩, hswf2, hok2⟩ := Library.bind_ok_inv hrest; simp only [uncurry_apply_pair] at hok2; obtain rfl := Library.ok_inj hok2
      obtain ⟨sent2, v2, w2, f2, hq2, hrf2, hrd2, hvf2, hnh2, hmv2, hinv2, hr2, hv2_held, hready2, _⟩ :=
        send_waiting_for_moves driver portRoom routeRoom slotRoom hPorts hSlots rule s1 s2 port false b2 v1 hlink hinv1
          (hrf1.table.now.trans ((htf0.now.trans hnow).trans hvf1.now.symm)) hr1 hv1_held hready1 (fun _ => ⟨hb1 rfl rfl, hextra⟩) hswf2
      exact ⟨sent1 ++ sent2, v2, w2, f2, hq2, sendRouterFrame_trans (sendRouterFrame_trans hrf0 hrf1) hrf2,
        by simpa only [List.nil_append] using sendRecordDelta_trans (sendRecordDelta_trans hrd0 hrd1) hrd2,
        sendViewFrame_trans hvf1 hvf2, by rw [handedOver_append, hnh1, hnh2]; rfl, moves_trans rule hmv1 hmv2, hinv2, hr2, hv2_held, hready2⟩
  have hv_eq : { v with held := v.held } = v := by cases v; rfl
  cases o with
  | none =>
    dsimp only at hrun; rw [bind_ok] at hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none
    have hmeta := Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl)
    exact hfinish { s.table with ports := all_back (at_back none) } ⟨portsSameOwn_of_onlyMeta hmeta, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (sendRecordDelta_of_onlyMeta hmeta) (hv_eq ▸ hlink.of_meta_and_held hinv (portsLinkEq_of_onlyMeta hmeta) (List.Sublist.refl _)) hrun
  | some used =>
    dsimp only at hrun; rw [bind_ok] at hrun; have hget := port_getElem?_of_bind_some ho.symm
    let u' : interface.Used (Recorded D) := { used with wake := core.num.U64.MAX, is_blocked := false }
    obtain ⟨_, hlen, hne, heq⟩ := hback (some u')
    have heq' : (portsIn (all_back (at_back (some u'))))[port.val]? = some ⟨some u'⟩ := by rw [heq, hget]; rfl
    exact hfinish { s.table with ports := all_back (at_back (some u')) }
      ⟨portsRel_of_write (fun _ => ⟨rfl, rfl⟩) hget hlen hne heq' ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (sendRecordDelta_of_write hget hne heq' rfl (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl) (Nat.le_refl _))
      (hv_eq ▸ hlink.of_meta_and_held hinv (portsRel_of_write (fun _ => ⟨rfl, rfl, rfl⟩) hget hlen hne heq' ⟨rfl, rfl, rfl⟩) (List.Sublist.refl _)) hrun

end SendFromProofs

end RouterProofs.Contained.Top
