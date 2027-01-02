import UdpLayer.Lemmas.QueueRevoke
import UdpLayer.Lemmas.QueueSizes
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Lemmas.Sim.NamedSource
import UdpLayer.Lemmas.Sim.Sockets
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
theorem sendOf_revoke {c : Cfg} {pay : List U8} {m : Meta} {t : Udp.Host.Taken}
    {host : Udp.Host.State} {p : Udp.Host.ReceivePort} {port : U16}
    (hp : p.port = port.val) (hnot : host.bootstrap.contains p = false)
    (h : SendOf c pay m t) :
    SendOf c pay (revokeMeta port m) (permitAfter host p t) := by
  have hends : Udp.Host.EndsSend (Message := Msg) host (.permitBootstrap p)
      (.bootstrap .permitted) t.req = Udp.Host.FromZero p.port t.req := by
    show (!(host.bootstrap.contains p) && Udp.Host.FromZero p.port t.req) = _
    rw [hnot]
    rfl
  obtain ⟨o, ho⟩ := h.outbound
  have hent := ho.entry
  have same_ (specified : o.check ≠ .Unspecified) (kept : permitAfter host p t = t) :
      SendOf c pay (revokeMeta port m) (permitAfter host p t) := by
    have hkeep : revokeMeta port m = m := by
      unfold revokeMeta
      rw [hent]
      cases is : o.check <;> simp_all
    rw [hkeep, kept]
    exact h
  have not_ends (zero : Udp.Host.FromZero p.port t.req = false) : permitAfter host p t = t :=
    Udp.Host.Taken.after_of_not_ends (hends.trans zero)
  cases ho.source with
  | named specified _ names _ asked _ =>
    refine same_ specified (not_ends ?_)
    rcases asked with is | is <;> simp [Udp.Host.FromZero, is, namedSource_not_zero names]
  | unnamed checked _ asked _ =>
    exact same_ (by rcases checked with is | is <;> rw [is] <;> nofun) (not_ends (by simp [Udp.Host.FromZero, asked]))
  | revoked hrv _ =>
    exact same_ (by rw [hrv.revoked]; nofun) (Udp.Host.Taken.after_of_ended
      (h.ended.trans ((revokedEntry_iff hent).2 hrv.revoked)))
  | boot hbs reported =>
    have hU := hbs.unspecified
    by_cases hsp : o.srcPort = port
    · have hrev : revokeMeta port m =
          { m with entry := .Outbound o.srcPort .Revoked o.tos o.ttl o.df o.options } := by
        unfold revokeMeta
        rw [hent, hU]
        simp [hsp]
      have hfz : Udp.Host.FromZero p.port t.req = true := by
        unfold Udp.Host.FromZero
        have hsp' := ho.src_port
        rw [hsp] at hsp'
        simp [hbs.asked, hbs.v4, hbs.zero, ← hsp', hp]
      unfold permitAfter
      rw [hrev, Udp.Host.Taken.after_of_ends (by exact hends.trans hfz)]
      exact { h with
        outbound := ⟨{ o with check := .Revoked },
          { ho with
            entry := rfl
            source := .revoked { revoked := rfl, boot := { hbs with unspecified := rfl } } reported }⟩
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
      rw [hkeep, Udp.Host.Taken.after_of_not_ends (by exact hends.trans hfz)]
      exact h

/-- An entry revoked may go as before: only the mark of a send from 0.0.0.0 changes. -/
theorem FixedSend.revoked {c : Cfg} {m : Meta} {t : Udp.Host.Taken} {host : Udp.Host.State} {p : Udp.Host.ReceivePort}
    (port : U16) (h : FixedSend c m t) : FixedSend c (revokeMeta port m) (permitAfter host p t) := by
  unfold revokeMeta
  split
  · split
    · exact { h with own := .inl rfl }
    · exact { h with }
  · exact { h with }

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The sockets of rows revoked are those of the rows before, one for one. -/
theorem _root_.UdpEffect.RevokeRowsOut.each {port : U16} {n : Usize} {t t' : R}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hout : UdpEffect.RevokeRowsOut mem port n 0#usize t t') : SameSockets mem t t' n where
  count := hout.count
  row i inside := by
    cases hout.revoked i (Nat.zero_le _) inside with
    | empty before after => exact .inl ⟨before, after⟩
    | socket before call after =>
      exact .inr ⟨_, _, before, after, ⟨rfl, rfl, rfl, rfl⟩, rfl, revoke_unspecified_sizes hM _ call⟩

/-- Revoking keeps every row's socket where it was, its queued datagrams waiting
for the same lookups. -/
theorem _root_.UdpEffect.RevokeRowsOut.waits {port : U16} {n : Usize} {t t' : R}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hout : UdpEffect.RevokeRowsOut mem port n 0#usize t t') : SameWaits mem t t' n := by
  intro j hj
  cases hout.revoked j (Nat.zero_le _) hj with
  | empty before after => exact .inl ⟨before, after⟩
  | socket before call after =>
    refine .inr ⟨_, _, before, after, fun packets w => w.congr (fun es met pay v => ?_) rfl⟩
    obtain ⟨q'', met', out⟩ := revoke_view _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM v port
    obtain rfl := Library.ok_inj (out.call.symm.trans call)
    exact ⟨_, met', pay, out.view, by simp [revokeMeta_wait]⟩

/-- What a bootstrap permission call leaves of the send queues: each row's
socket where it was, its queued datagrams waiting for the same lookups; and any
per-row reading of the sends taken still a reading, each send after the call
(`A`). -/
structure PermitRows (mem : memory.Memory X M P R AD) (c : Cfg) (s s' : Udp X M P R AD) (q q' : Udp.Host.Run) (ups ups' : List Up')
    (n : Usize) (A : Udp.Host.Taken → Udp.Host.Taken) : Prop where
  /-- What the queued datagrams wait for. -/
  waits : SameWaits mem s.rows s'.rows n
  /-- Each row's sends, after the call. -/
  rows : ∀ g, RowsWithSends mem c s q ups n g → RowsWithSends mem c s' q' ups' n (fun i => (g i).map A)

/-- The rows revoked on the permission's port stand for the sends taken, each
after the permission. -/
theorem rows_revoke
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    {port : U16} {p : Udp.Host.ReceivePort}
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
      exact { r0 with
        rx := RxQueue.socket r0.rx rfl rfl rfl rfl
        tx := ⟨_, met', pay, { htq with
          view := hro.view
          sends := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (htq.sends.imp fun _ _ => sendOf_revoke hp hnot))
          fixed := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (htq.fixed.imp fun _ _ => .revoked port))
          packed := (runs_revoked (es := es) port).symm ▸ htq.packed }⟩
        slot := by simpa [Udp.Host.Taken.after] using r0.slot }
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
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {port : U16} {p : Udp.Host.ReceivePort}
    (hp : p.port = port.val) (hnot : q.host.bootstrap.contains p = false)
    {t' : R} (hout : UdpEffect.RevokeRowsOut mem port n 0#usize s.rows t') :
    Sim mem c { s with rows := t' } { q with sending := q.sending.map (permitAfter q.host p) }
      ups n := by
  obtain ⟨g, rows⟩ := hs.rows
  refine sim_sockets hRows hs (hout.each hM) (rows_revoke hM hp hnot hout rows)
    (hs.waits.congr fun i sock inside read => ?_) hs.errs hs.sentBound
  cases hout.revoked i (Nat.zero_le _) inside with
  | empty _ after => rw [after] at read; cases Library.ok_inj read
  | socket before call after =>
    obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read))
    exact ⟨_, before, id⟩

end UdpLayerSim
