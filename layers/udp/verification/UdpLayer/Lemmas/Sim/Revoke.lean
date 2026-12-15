import UdpLayer.Lemmas.QueueRevoke
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.SendSource
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Inv.SendQueues

/-! # A new bootstrap permission ends what was held under an old one

When a receive port `p` that did not hold the bootstrap permission is given
it, `rfc/udp` ends every held send made from 0.0.0.0 on `p`'s port
(`Taken.after`, `EndsSend`); `permit_bootstrap` revokes each send queue's
entries from 0.0.0.0 on that port (`revoke_ended`). `sendOf_revoke`: an entry
revoked stands for its send after the permission; `rows_revoke` and
`sim_revoke`: the rows revoked stand for the sends taken, mapped. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

/-- A held send after the bootstrap permission is given to `p`. -/
abbrev permitAfter (host : Udp.Host.State) (p : Udp.Host.ReceivePort) :
    Udp.Host.Taken → Udp.Host.Taken :=
  Udp.Host.Taken.after host (.permitBootstrap (Message := Msg) p) (.bootstrap .permitted)

/-- An entry revoked on `port` stands for its send after the bootstrap
permission is given to `p` on that port, which did not hold it. -/
theorem sendOf_revoke {c : Cfg} (hcfg : CfgOk c) {pay : List U8} {m : Meta} {t : Udp.Host.Taken}
    {host : Udp.Host.State} {p : Udp.Host.ReceivePort} {port : U16}
    (hp : p.port = port.val) (hnot : host.bootstrap.contains p = false)
    (h : SendOf c pay m t) :
    SendOf c pay (revokeMeta port m) (permitAfter host p t) := by
  have hends : ∀ req, Udp.Host.EndsSend (Message := Msg) host (.permitBootstrap p)
      (.bootstrap .permitted) req = Udp.Host.FromZero p.port req := by
    intro req
    show (!(host.bootstrap.contains p) && Udp.Host.FromZero p.port req) = _
    rw [hnot]
    rfl
  obtain ⟨o, ho⟩ := h.outbound
  have hent := ho.entry
  have hsrc := h.source
  rcases ho.source with hcs | hbs | hrv
  · have hkeep : revokeMeta port m = m := by
      unfold revokeMeta
      rw [hent]
      have hsu := hcs.specified
      generalize o.check = sc at hsu
      cases sc <;> simp_all
    have hzero : (toAddress m.local).zero = false := by
      obtain ⟨A, hsf⟩ := src_facts hcfg (hcs.held.imp id And.left) hcs.resolved
      exact hsf.not_zero
    have hfz : Udp.Host.FromZero p.port t.req = false := by
      unfold Udp.Host.FromZero
      cases hreq : t.req.source with
      | none => simp
      | some a =>
        have ha : a = toAddress m.local := by
          simp only [Udp.Host.sendSource, hreq] at hsrc
          exact Option.some.inj hsrc
        subst ha
        simp [hzero]
    unfold permitAfter
    rw [hkeep, Udp.Host.Taken.after_of_not_ends (by rw [hends, hfz])]
    exact h
  · have hU := hbs.unspecified
    by_cases hsp : o.srcPort = port
    · have hrev : revokeMeta port m =
          { m with entry := .Outbound o.srcPort .Revoked o.tos o.ttl o.df } := by
        unfold revokeMeta
        rw [hent, hU]
        simp [hsp]
      have hfz : Udp.Host.FromZero p.port t.req = true := by
        unfold Udp.Host.FromZero
        have hsp' := ho.src_port
        rw [hsp] at hsp'
        simp [hbs.asked, hbs.v4, hbs.zero, ← hsp', hp]
      unfold permitAfter
      rw [hrev, Udp.Host.Taken.after_of_ends (by rw [hends, hfz])]
      exact { h with
        outbound := ⟨{ o with check := .Revoked },
          { ho with
            entry := rfl
            source := Or.inr (Or.inr
              { revoked := rfl
                boot :=
                  { unspecified := rfl, acquiring := hbs.acquiring, v4 := hbs.v4, zero := hbs.zero
                    boot_send := hbs.boot_send, asked := hbs.asked } }) }⟩
        ended := rfl }
    · have hkeep : revokeMeta port m = m := by
        unfold revokeMeta
        rw [hent, hU]
        simp [hsp]
      have hfz : Udp.Host.FromZero p.port t.req = false := by
        unfold Udp.Host.FromZero
        have hsp' := ho.src_port
        have hne : t.req.srcPort ≠ p.port := by
          rw [← hsp', hp]
          exact fun e => hsp (UScalar.eq_of_val_eq e)
        simp [hne]
      unfold permitAfter
      rw [hkeep, Udp.Host.Taken.after_of_not_ends (by rw [hends, hfz])]
      exact h
  · have hkeep : revokeMeta port m = m := by
      unfold revokeMeta
      rw [hent, hrv.revoked]
    have hend : t.ended = true := by
      rw [h.ended]
      exact (revokedEntry_iff hent).2 hrv.revoked
    unfold permitAfter
    rw [hkeep, Udp.Host.Taken.after_of_ended hend]
    exact h

theorem forall₂_sendOf_revoke {c : Cfg} (hcfg : CfgOk c) {pay : List U8}
    {host : Udp.Host.State} {p : Udp.Host.ReceivePort} {port : U16}
    (hp : p.port = port.val) (hnot : host.bootstrap.contains p = false) :
    ∀ {es : List Meta} {g : List Udp.Host.Taken}, List.Forall₂ (SendOf c pay) es g →
      List.Forall₂ (SendOf c pay) (es.map (revokeMeta port)) (g.map (permitAfter host p))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h1 h2 =>
    .cons (sendOf_revoke hcfg hp hnot h1) (forall₂_sendOf_revoke hcfg hp hnot h2)

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The sockets of rows revoked are those of the rows before, one for one. -/
theorem _root_.UdpEffect.RevokeRowsOut.fw {port : U16} {n : Usize} {t t' : R}
    (hout : UdpEffect.RevokeRowsOut mem port n 0#usize t t') (i : Usize) (s0 : Socket M P)
    (hi : i.val < n.val) (h : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0)) :
    ∃ s1, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1) ∧ SameSocket s1 s0 := by
  cases hout.revoked i (Nat.zero_le _) hi with
  | empty before _ => rw [before, Result.ok.injEq] at h; cases h
  | socket before _ after =>
    rw [before, Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨_, after, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem _root_.UdpEffect.RevokeRowsOut.bw {port : U16} {n : Usize} {t t' : R}
    (hout : UdpEffect.RevokeRowsOut mem port n 0#usize t t') (i : Usize) (s1 : Socket M P)
    (hi : i.val < n.val) (h : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1)) :
    ∃ s0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0) ∧ SameSocket s1 s0 := by
  cases hout.revoked i (Nat.zero_le _) hi with
  | empty _ after => rw [after, Result.ok.injEq] at h; cases h
  | socket before _ after =>
    rw [after, Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨_, before, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Revoking keeps every row's socket where it was, its send queue as long
and its resolution marker the same. -/
theorem _root_.UdpEffect.RevokeRowsOut.shape {port : U16} {n : Usize} {t t' : R}
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hout : UdpEffect.RevokeRowsOut mem port n 0#usize t t') : SameSendShape mem t t' := by
  intro j
  by_cases hj : j.val < n.val
  · cases hout.revoked j (Nat.zero_le _) hj with
    | empty before after => exact .inl ⟨before, after⟩
    | socket before call after =>
      have hl := congrArg Queue.len (revoke_rest _ _ _ _ call)
      exact .inr ⟨_, _, before, after, hl, rfl⟩
  · obtain ⟨o, _, hat⟩ := hlaw.agree t j
    have hsame := hout.outside j (Or.inr (by omega))
    cases o with
    | none => exact .inl ⟨hat.row, by rw [hsame, hat.row]⟩
    | some sk => exact .inr ⟨sk, sk, hat.row, by rw [hsame, hat.row], rfl, rfl⟩

/-- A per-row reading of the sends taken holds of a reading with the same
held datagrams and sends taken, the handles naming the same ports. -/
theorem RowsWithSends.congr {c : Cfg} {s : Udp X M P R AD} {q q' : Udp.Host.Run}
    {ups ups' : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken}
    (rows : RowsWithSends mem c s q ups n g) (held : q'.host.held = q.host.held)
    (sending : q'.sending = q.sending) (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    RowsWithSends mem c s q' ups' n g := by
  obtain ⟨hg, hgn, hperm⟩ := rows
  refine ⟨fun i sk hi h => row_congr (hg i sk hi h) held (hu i), fun i hi h => ?_, by rw [sending]; exact hperm⟩
  obtain ⟨h1, h2⟩ := hgn i hi h
  exact ⟨h1, by rw [hu]; exact h2⟩

/-- What a bootstrap permission call leaves of the send queues: each row's
socket where it was, its send queue as long and its resolution marker the
same; and any per-row reading of the sends taken still a reading, each send
after the call (`A`). -/
structure PermitRows (mem : memory.Memory X M P R AD) (c : Cfg) (s s' : Udp X M P R AD) (q q' : Udp.Host.Run) (ups ups' : List Up')
    (n : Usize) (A : Udp.Host.Taken → Udp.Host.Taken) : Prop where
  /-- The rows' sockets and the shape of their send queues. -/
  shape : SameSendShape mem s.rows s'.rows
  /-- Each row's sends, after the call. -/
  rows : ∀ g, RowsWithSends mem c s q ups n g → RowsWithSends mem c s' q' ups' n (fun i => (g i).map A)

/-- The rows revoked on the permission's port stand for the sends taken, each
after the permission. -/
theorem rows_revoke
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {port : U16} {p : Udp.Host.ReceivePort}
    (hp : p.port = port.val) (hnot : q.host.bootstrap.contains p = false)
    {t' : R} (hout : UdpEffect.RevokeRowsOut mem port n 0#usize s.rows t')
    {g : Nat → List Udp.Host.Taken} (rows : RowsWithSends mem c s q ups n g) :
    RowsWithSends mem c { s with rows := t' } { q with sending := q.sending.map (permitAfter q.host p) }
      ups n (fun i => (g i).map (permitAfter q.host p)) := by
  obtain ⟨hg, hgn, hperm⟩ := rows
  refine ⟨fun i sk hi hsk => ?_, fun i hi hsk => ?_, ?_⟩
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some sk) at hsk
    cases hout.revoked i (Nat.zero_le _) hi with
    | empty _ after => rw [after, Result.ok.injEq] at hsk; cases hsk
    | socket before call after =>
      rw [after, Result.ok.injEq, Option.some.injEq] at hsk
      subst hsk
      have r0 := hg i _ hi before
      obtain ⟨es, met, pay, htq⟩ := r0.tx
      obtain ⟨q'', met', hro⟩ := revoke_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM htq.view port
      have hq := Library.ok_inj (hro.call.symm.trans call)
      subst hq
      exact {
        handle := r0.handle
        rx := RxQueue.socket r0.rx rfl rfl rfl rfl
        tx := ⟨_, met', pay, {
          view := hro.view
          cap := htq.cap
          sends := forall₂_sendOf_revoke hs.config.cfg_ok hp hnot htq.sends }⟩ }
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok none at hsk
    cases hout.revoked i (Nat.zero_le _) hi with
    | empty before _ =>
      obtain ⟨h1, h2⟩ := hgn i hi before
      exact ⟨by simp only [h1, List.map_nil], h2⟩
    | socket _ _ after => rw [after, Result.ok.injEq] at hsk; cases hsk
  · rw [← List.map_flatMap]
    exact hperm.map _

/-- Revoking every send queue on the permission's port keeps `Sim`, the sends
taken each after the permission. -/
theorem sim_revoke
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {port : U16} {p : Udp.Host.ReceivePort}
    (hp : p.port = port.val) (hnot : q.host.bootstrap.contains p = false)
    {t' : R} (hout : UdpEffect.RevokeRowsOut mem port n 0#usize s.rows t') :
    Sim mem c { s with rows := t' } { q with sending := q.sending.map (permitAfter q.host p) }
      ups n := by
  have hcount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok n := by
    rw [hout.count, hs.count]
  obtain ⟨g, rows⟩ := hs.rows
  refine sim_frame hs [.rows] [.sending] (by sim_same) (by sim_kept) ?_
  sim_rest
  case count => exact hcount
  case slots =>
    show Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst t' = c.slotCount
    rw [udpSlotCount_replace mem.fictionet_corelayerRowsSelf_RowsSocketInst hs.count hcount
      (fun i hi => ⟨fun ⟨s1, h1⟩ => let ⟨s0, h0, _⟩ := hout.bw i s1 hi h1; ⟨s0, h0⟩,
        fun ⟨s0, h0⟩ => let ⟨s1, h1, _⟩ := hout.fw i s0 hi h0; ⟨s1, h1⟩⟩), hs.slots]
  case ports =>
    intro p'
    rw [hs.ports p']
    constructor
    · rintro ⟨i, si, hb, rfl⟩
      obtain ⟨s1, h1, e⟩ := hout.fw i si hb.lt hb.row
      exact ⟨i, s1, { lt := hb.lt, row := h1, bound := by rw [e.port]; exact hb.bound },
        e.portOfSock.symm⟩
    · rintro ⟨i, s1, hb, rfl⟩
      obtain ⟨s0, h0, e⟩ := hout.bw i s1 hb.lt hb.row
      exact ⟨i, s0, { lt := hb.lt, row := h0, bound := by rw [← e.port]; exact hb.bound },
        e.portOfSock⟩
  case apart =>
    intro i j si sj hi hj hsi hsj hpi hpj hij
    obtain ⟨si0, hsi0, ei⟩ := hout.bw i si hi hsi
    obtain ⟨sj0, hsj0, ej⟩ := hout.bw j sj hj hsj
    rw [ei.portOfSock, ej.portOfSock]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← ei.port]; exact hpi)
      (by rw [← ej.port]; exact hpj) hij
  case rows => exact ⟨fun i => (g i).map (permitAfter q.host p), rows_revoke hM hs hp hnot hout rows⟩
  case boot => exact boot_congr hs.boot rfl hout.fw hout.bw

end UdpLayerSim
