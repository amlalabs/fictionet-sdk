import UdpLayer.Lemmas.Sim.Sockets
import UdpLayer.Effect.Call
import UdpLayer.Inv.SendQueues
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sendable
import UdpLayer.Lemmas.Memory
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Bootstrap
import UdpLayer.Effect.PortShared
import UdpLayer.Lemmas.Sim.Revoke

/-! # The bootstrap permission

`permit_sim`: the application's call permitting a socket's bootstrap
permission (`ToUdp::PermitBootstrap`), handled as `rfc/udp`'s
`permitBootstrap`: permitted for a socket bound to a port, to every IPv4
address and to no remote, that no other socket shares the port of, in a memory
whose sockets may hold it; refused otherwise. `end_sim`: the call ending it
(`ToUdp::EndBootstrap`), handled as `endBootstrap`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

variable {mem} in
/-- Setting one socket's bootstrap permission keeps `Sim`, the reading's
state now with bootstrap ports `B'` that the new rows hold (`BootOk`). -/
theorem sim_set_boot
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) {at' : Usize} {s0 : Socket M P}
    {back : Option (Socket M P) → R} (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some s0))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some s0, back)) (b : Bootstrap)
    {B' : List Udp.Host.ReceivePort}
    (hB : BootOk mem c (back (some { s0 with bootstrap := b })) B' n)
    {ups' : List Up'} (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim mem c ({ s with rows := back (some { s0 with bootstrap := b }) } :
      Udp X M P R AD) { q with host := { q.host with bootstrap := B' } } ups' n := by
  set s1 : Socket M P := { s0 with bootstrap := b } with hs1
  have hwrit := hRows.law.write s.rows at' s0 back hrm s1
  have hcnt := hwrit.count
  have hrows := hwrit.rows
  have hpo : portOfSock s1 = portOfSock s0 := rfl
  have conv : ∀ k sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) k = ok (some sk) →
      ∃ sk0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows k = ok (some sk0) ∧ portOfSock sk = portOfSock sk0 ∧
        sk.port = sk0.port := by
    intro k sk h
    rw [hrows] at h
    by_cases e : k = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨s0, hrow, hpo, rfl⟩
    · rw [ite_eq_right e] at h; exact ⟨sk, h, rfl, rfl⟩
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  refine sim_frame hs [.rows] [.hostBootstrap] (by sim_same) (by sim_kept) ?_
  sim_rest
  case waits => exact hs.waits.write hRows hrow hrm id
  case count => exact by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count (back (some s1)) = ok n; rw [hcnt, hs.count]
  case slots => exact by show Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some s1)) = c.slotCount
                         rw [udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hrow hrm, hs.slots]
  case' ports => refine fun p => ?_
  · show p ∈ q.host.ports ↔ _
    rw [hs.ports p]
    constructor
    · rintro ⟨i, si, hbi, rfl⟩
      have hsi := hbi.row
      by_cases e : i = at'
      · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨i, s1, { hbi with row := (by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) i = _; rw [hrows]; simp) }, hpo.symm⟩
      · exact ⟨i, si, { hbi with row := (by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) i = _; rw [hrows, ite_eq_right e]; exact hsi) }, rfl⟩
    · rintro ⟨i, si, hbi, rfl⟩
      have hi := hbi.lt
      have hsi := hbi.row
      have hpi := hbi.bound
      obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
      exact ⟨i, si0, { hbi with row := hsi0, bound := (by rw [← hpi']; exact hpi) }, hpoi⟩
  case' apart => refine fun i j si sj hi hj hsi hsj hpi hpj hij => ?_
  · show ¬ (portOfSock si).Overlaps (portOfSock sj)
    obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
    obtain ⟨sj0, hsj0, hpoj, hpj'⟩ := conv j sj hsj
    rw [hpoi, hpoj]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← hpi']; exact hpi) (by rw [← hpj']; exact hpj) hij
  case' rows => refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j = ok (some sj) at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
      have hr0 := hg j s0 hj hrow
      exact ⟨by rw [hu]; exact hr0.handle, RxQueue.socket hr0.rx rfl rfl rfl rfl, hr0.tx⟩
    · rw [ite_eq_right e] at hsj
      exact row_congr (hg j sj hj hsj) rfl (hu j)
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j = ok none at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; simp at hsj
    · rw [ite_eq_right e] at hsj
      obtain ⟨h1, h2⟩ := hgn j hj hsj
      exact ⟨h1, by rw [hu]; exact h2⟩
  case boot => exact hB

variable {mem} in
/-- Setting one socket's bootstrap permission keeps any per-row reading of the
sends taken: the socket's queues are the same. -/
theorem rows_set_boot
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q q' : Udp.Host.Run} {ups ups' : List Up'} {n : Usize} {at' : Usize} {s0 : Socket M P}
    {back : Option (Socket M P) → R}
    (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some s0))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some s0, back))
    (b : Bootstrap) (held : q'.host.held = q.host.held) (sending : q'.sending = q.sending)
    (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) {g : Nat → List Udp.Host.Taken}
    (rows : RowsWithSends mem c s q ups n g) :
    RowsWithSends mem c ({ s with rows := back (some { s0 with bootstrap := b }) } : Udp X M P R AD)
      q' ups' n g := by
  obtain ⟨hg, hgn, hperm⟩ := rows
  have hrows := (hRows.law.write s.rows at' s0 back hrm { s0 with bootstrap := b }).rows
  refine ⟨fun j sj hj hsj => ?_, fun j hj hsj => ?_, by rw [sending]; exact hperm⟩
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { s0 with bootstrap := b }))
      j = ok (some sj) at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e
      rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj
      subst hsj
      have hr0 := hg j s0 hj hrow
      exact ⟨by rw [hu]; exact hr0.handle, by rw [held]; exact RxQueue.socket hr0.rx rfl rfl rfl rfl,
        hr0.tx⟩
    · rw [ite_eq_right e] at hsj
      exact row_congr (hg j sj hj hsj) held (hu j)
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { s0 with bootstrap := b }))
      j = ok none at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e
      rw [ite_eq_left rfl, Result.ok.injEq] at hsj
      cases hsj
    · rw [ite_eq_right e] at hsj
      obtain ⟨h1, h2⟩ := hgn j hj hsj
      exact ⟨h1, by rw [hu]; exact h2⟩

/-- A send taken after the application's call about the bootstrap
permission of `p`, answered `r`. -/
abbrev permitTaken (q : Udp.Host.Run) (p : Udp.Host.ReceivePort) (r : Udp.Host.BootstrapResult) :
    Udp.Host.Taken → Udp.Host.Taken :=
  Udp.Host.Taken.after q.host (.permitBootstrap (Message := Msg) p) (.bootstrap r)

/-- The state a permission call that permits leaves before it sets the permission:
the layer's state `s1` (the rows of `s`, each send queue revoked on the
socket's port when the socket held no permission), standing for the sends
taken each after the permission (`A`), with the socket `s0'` at `at'`. -/
structure PermitPrepared (hd : Usize) (c : Cfg) (s s1 : Udp X M P R AD) (q : Udp.Host.Run)
    (ups : List Up') (n : Usize) (A : Udp.Host.Taken → Udp.Host.Taken) (s0 s0' : Socket M P)
    (back1 : Option (Socket M P) → R) : Prop where
  /-- The native state after the revoke, if any. -/
  native : (match s0.bootstrap with
    | .Off => Udp.revoke_ended mem s s0.port
    | .Acquiring => ok s) = ok s1
  /-- `Sim` of it, the sends taken after the permission. -/
  sim : Sim mem c s1 { q with sending := q.sending.map A } ups n
  /-- Any per-row reading of the sends taken, after the permission. -/
  rows : ∀ g, RowsWithSends mem c s q ups n g →
    RowsWithSends mem c s1 { q with sending := q.sending.map A } ups n (fun i => (g i).map A)
  /-- The rows keep their sockets and the shape of their send queues. -/
  waits : SameWaits mem s.rows s1.rows n
  /-- The socket at `hd`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows hd = ok (some s0')
  /-- It is written back through `back1`. -/
  row_mut : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s1.rows hd = ok (some s0', back1)
  /-- It is the socket of `s` but for its send queue. -/
  same_socket : SameSocket s0' s0
  /-- Only the rows change. -/
  rest : s1 = { s with rows := s1.rows }
  /-- Every other socket is one of `s`, the same but for its send queue. -/
  others : ∀ j sj, j.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows j = ok (some sj) →
    ∃ sj0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj0) ∧
      SameSocket sj sj0

/-- The application's call permitting a socket's bootstrap permission
(`ToUdp::PermitBootstrap`), handled as `rfc/udp`'s `permitBootstrap`:
permitted for a socket bound to a port, to every IPv4 address and to no
remote, that no other socket shares the port of, in a memory whose sockets
may hold it; refused otherwise. A permission given to a socket that held
none revokes what was queued from 0.0.0.0 on its port: the sends taken are
each after the permission (`Taken.after`). -/
theorem permit_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.PermitBootstrap hd) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host (.permitBootstrap (handlePort ups hd)) (.bootstrap r) host'
        (x, out) s' { q with host := host', sending := q.sending.map (permitTaken q (handlePort ups hd) r) }
        ups n ∧
        PermitRows mem c s s' q
          { q with host := host', sending := q.sending.map (permitTaken q (handlePort ups hd) r) }
          ups (ups ++ [.answer (x, out)]) n (permitTaken q (handlePort ups hd) r)) := by
  have hu : ∀ o j, handlePort (ups ++ [.answer (some (.Bootstrap hd o), out)]) j = handlePort ups j :=
    fun o j => by simp only [handlePort_append]
  have hrefused : Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
      (.bootstrap .refused) q.host := by simp [Udp.Host.Step]
  have hmapid : ∀ l : List Udp.Host.Taken, l.map (permitTaken q (handlePort ups hd) .refused) = l :=
    Udp.Host.sending_after_eq_self (fun _ _ h => by cases h)
  have hB := hs.boot.mode
  have hBa := hs.boot.acquiring
  have hrefuse : Udp.call mem s
      now (.PermitBootstrap hd) out = ok (some (.Bootstrap hd .Refused), s, out) →
      ∃ x s', Returns (Udp.call mem s now (.PermitBootstrap hd) out) (x, s', out)
        (∃ r host', HostAnswer mem c q.host (.permitBootstrap (handlePort ups hd)) (.bootstrap r) host'
          (x, out) s' { q with host := host', sending := q.sending.map (permitTaken q (handlePort ups hd) r) }
          ups n ∧
          PermitRows mem c s s' q
            { q with host := host', sending := q.sending.map (permitTaken q (handlePort ups hd) r) }
            ups (ups ++ [.answer (x, out)]) n (permitTaken q (handlePort ups hd) r)) :=
    fun hc => ⟨_, s,
        { returns := hc,
          after := ⟨.refused, q.host,
            { step := hrefused, answer := rfl,
              sim := by rw [hmapid]; exact sim_ups hs (hu .Refused) },
            { waits := (SameSendQueues.refl hRows s.rows).waits n
              rows := fun g rows => by
                simp only [hmapid]
                exact rows.congr rfl rfl (hu .Refused) }⟩ }⟩
  have acquiring : BootstrapMode.acquiring
      mem s.bootstrap =
        ok (acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem hB]
    exact bootstrap_acquiring_spec mem c.boot s.bootstrap hs.bootstrapMode
  cases hcb : c.boot with
  | Off =>
    simp only [hB, hcb, acquiringOf] at acquiring
    apply hrefuse
    refine UdpEffect.call_permit_refused now out (why := .NotAcquiring) ?_
    unfold Udp.permit_bootstrap; simp [acquiring, hB, hcb]
  | Acquiring =>
  rw [hcb, acquiringOf] at acquiring
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows hd
  have hro := hrowAt.row
  rcases o with _ | s0
  · apply hrefuse
    refine UdpEffect.call_permit_refused now out (why := .NotBound) ?_
    unfold Udp.permit_bootstrap; simp [acquiring, hro]
  by_cases hp0 : s0.port = 0#u16
  · apply hrefuse
    refine UdpEffect.call_permit_refused now out (why := .NotBound) ?_
    unfold Udp.permit_bootstrap
    simp [acquiring, hro, hp0]
    cases s0.bootstrap <;> simp
  by_cases har : (core.option.Option.is_some s0.address || core.option.Option.is_some s0.remote) = true
  · apply hrefuse
    have har2 : s0.address.isSome = true ∨ s0.remote.isSome = true := by
      simpa [core.option.Option.is_some] using har
    refine UdpEffect.call_permit_refused now out (why := .NotAnyIpv4) ?_
    unfold Udp.permit_bootstrap
    simp [acquiring, hro, hp0, har2]
    cases s0.bootstrap <;> simp
  have hna : s0.address = none := by
    cases h : s0.address
    · rfl
    · simp [h, core.option.Option.is_some] at har
  have hnr : s0.remote = none := by
    cases h : s0.remote
    · rfl
    · simp [h, core.option.Option.is_some] at har
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.past s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨shared, hps, halone⟩ := UdpEffect.port_shared_spec mem hRows.law s hd s0.port n hs.count
  cases shared
  swap
  · apply hrefuse
    refine UdpEffect.call_permit_refused now out (why := .PortShared) ?_
    unfold Udp.permit_bootstrap
    simp only [acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
    cases s0.bootstrap <;> simp [hna, hnr, hps]
  have hother := halone rfl
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hhd : handlePort ups hd = portOfSock s0 := by
    rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
  set p := portOfSock s0 with hpdef
  have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, { lt := hn, row := hro, bound := hp0 }, rfl⟩
  have hpv : ∀ x : Socket M P, (portOfSock x).port = p.port → x.port = s0.port := fun x h =>
    UScalar.eq_of_val_eq h
  have hbind : Udp.Host.BootstrapBinding q.host.ports p := by
    refine UdpClause.bootstrapBinding_iff.2
      { port_ne := fun h => hp0 (UScalar.eq_of_val_eq (by simpa [hpdef, portOfSock] using h)),
        address := Or.inl (by simp [hpdef, portOfSock, hna]),
        remote := (by simp [hpdef, portOfSock, hnr, remoteOf]),
        alone := ?_ }
    intro q' hq' hne
    obtain ⟨j, sj, hbj, rfl⟩ := (hs.ports q').1 hq'
    have hj := hbj.lt
    have hsj := hbj.row
    intro hpe
    by_cases e : j = hd
    · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
    · exact hother j hj sj hsj e (hpv sj hpe)
  set A := permitTaken q (handlePort ups hd) .permitted with hA
  -- The state the call leaves before it sets the permission.
  obtain ⟨s1, s0', back1, prep⟩ : ∃ s1 s0' back1, PermitPrepared mem hd c s s1 q ups n A s0 s0' back1 := by
    cases hb0 : s0.bootstrap with
    | Acquiring =>
      have hin : q.host.bootstrap.contains p = true := by
        rw [List.contains_iff_mem]
        have hat : BootAt mem c s.rows n hd s0 := {
          lt := hn, row := hro, bound := hp0, acquiring := hb0, boot := hcb }
        exact (hs.boot.ports p).2 ⟨hd, s0, hat, rfl⟩
      have hAid : ∀ l : List Udp.Host.Taken, l.map A = l := by
        intro l
        refine (List.map_congr_left fun t _ => Udp.Host.Taken.after_of_not_ends ?_).trans (List.map_id _)
        show (!(q.host.bootstrap.contains (handlePort ups hd)) && _) = false
        rw [hhd, hin]
        rfl
      refine ⟨s, s0, back, {
        native := (by simp [hb0])
        sim := (by rw [hAid]; exact hs)
        rows := fun g' rows' => (by simp only [hAid]; exact rows')
        waits := (SameSendQueues.refl hRows s.rows).waits n
        row := hro
        row_mut := hrowAt.row_mut
        same_socket := SameSocket.refl s0
        rest := rfl
        others := fun j sj _ h => ⟨sj, h, SameSocket.refl sj⟩ }⟩
    | Off =>
      have hnot : q.host.bootstrap.contains p = false := by
        rw [Bool.eq_false_iff]
        intro hin
        rw [List.contains_iff_mem] at hin
        obtain ⟨j, sj, hbat, hpj⟩ := (hs.boot.ports p).1 hin
        by_cases e : j = hd
        · subst e
          have hsj := hbat.row
          rw [hro, Result.ok.injEq, Option.some.injEq] at hsj
          subst hsj
          have hacq := hbat.acquiring
          rw [hb0] at hacq
          cases hacq
        · exact hother j hbat.lt sj hbat.row e (hpv sj (by rw [← hpj]))
      have hcan : ∀ j sk, j.val < n.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
          ∃ q', Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk.tx s0.port = ok q' := by
        intro j sk hj hsk
        obtain ⟨es, met, pay, htq⟩ := (hg j sk hj hsk).tx
        obtain ⟨q', met', hro'⟩ := revoke_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM htq.view s0.port
        exact ⟨q', hro'.call⟩
      obtain ⟨t', hrev, hout⟩ := UdpEffect.revoke_ended_spec mem hRows.law hRows.none_back s s0.port n
        hs.count hcan
      obtain ⟨s0', hro1, hsame⟩ := hout.fw hd s0 hn hro
      obtain ⟨o1, back1, hat1⟩ := hRows.law.agree t' hd
      rw [hat1.row] at hro1
      cases o1 with
      | none => rw [Result.ok.injEq] at hro1; cases hro1
      | some s0'' =>
        rw [Result.ok.injEq, Option.some.injEq] at hro1
        subst hro1
        have hpp : p.port = s0.port.val := rfl
        have hAeq : A = permitAfter q.host p := by simp only [hA, permitTaken, permitAfter, hhd]
        refine ⟨{ s with rows := t' }, s0'', back1, { hat1 with
          native := (by simp [hb0, hrev])
          sim := ?_
          rows := ?_
          waits := hout.waits hM
          same_socket := hsame
          rest := rfl
          others := fun j sj hj h => hout.bw j sj hj h }⟩
        · rw [hAeq]; exact sim_revoke hM hs hpp hnot hout
        · intro g' rows'
          rw [hAeq]
          exact rows_revoke hM hpp hnot hout rows'
  have hsame := prep.same_socket
  have hs1 := prep.sim
  set qm : Udp.Host.Run := { q with sending := q.sending.map A } with hqm
  have hcall0 : Udp.call mem s now (.PermitBootstrap hd) out =
      ok (some (.Bootstrap hd .Permitted),
        { s1 with rows := back1 (some { s0' with bootstrap := .Acquiring }) }, out) := by
    have hnat := prep.native
    refine UdpEffect.call_permitted now out ?_
    unfold Udp.permit_bootstrap
    simp only [acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
    cases hb0 : s0.bootstrap <;> simp_all [hna, hnr, hps, prep.row_mut]
  set s1' : Socket M P := { s0' with bootstrap := .Acquiring } with hs1'
  have hwrit := hRows.law.write s1.rows hd s0' back1 prep.row_mut s1'
  have hrows := hwrit.rows
  set B' := p :: q.host.bootstrap.filter (fun x => x != p) with hB'
  have hBp1 := hs1.boot.ports
  have hpo : portOfSock s0' = p := hsame.portOfSock
  have hboot : BootOk mem c (back1 (some s1')) B' n := by
    refine { mode := hB, ports := fun p' => ?_, acquiring := fun i si hi hsi hb => ?_ }
    · rw [hB', List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · rintro (rfl | ⟨hin, hne⟩)
        · have hat : BootAt mem c (back1 (some s1')) n hd s1' := {
            lt := hn
            row := (by rw [hrows]; simp)
            bound := (by rw [hs1', hsame.port]; exact hp0)
            acquiring := rfl
            boot := hcb }
          exact ⟨hd, s1', hat, hpo.symm⟩
        · obtain ⟨j, sj, hbat, rfl⟩ := (hBp1 p').1 hin
          have hsj := hbat.row
          have e : j ≠ hd := fun e => by
            subst e; rw [prep.row, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne hpo
          exact ⟨j, sj, { hbat with row := by rw [hrows, ite_eq_right e]; exact hsj }, rfl⟩
      · rintro ⟨j, sj, hbat', rfl⟩
        have hj := hbat'.lt
        have hsj := hbat'.row
        rw [hrows] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact Or.inl hpo
        · rw [ite_eq_right e] at hsj
          have hat : BootAt mem c s1.rows n j sj := { hbat' with row := hsj, boot := hcb }
          refine Or.inr ⟨(hBp1 _).2 ⟨j, sj, hat, rfl⟩, fun hpe => ?_⟩
          obtain ⟨sj0, hsj00, hsame0⟩ := prep.others j sj hj hsj
          exact hother j hj sj0 hsj00 e (by rw [← hsame0.port]; exact hpv sj (by rw [hpe]))
    · rw [hrows] at hsi
      by_cases e : i = hd
      · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨by rw [hs1', hsame.port]; exact hp0, by rw [hs1', hsame.address]; exact hna,
          by rw [hs1', hsame.remote]; exact hnr⟩
      · rw [ite_eq_right e] at hsi
        exact hs1.boot.acquiring i si hi hsi hb
  refine ⟨_, _,
      { returns := hcall0,
        after := ⟨.permitted, { q.host with bootstrap := B' },
          { step := ⟨by rw [hhd]; exact hpmem, by rw [hhd]; exact hbind, by rw [hhd]⟩,
            answer := rfl,
            sim := sim_set_boot hRows hs1 prep.row prep.row_mut .Acquiring hboot (hu .Permitted) },
          { waits := prep.waits.trans (SameSendQueues.write hRows prep.row prep.row_mut (new := s1') rfl |>.waits n)
            rows := fun g' rows' => rows_set_boot (q := qm)
              (q' := { q with host := { q.host with bootstrap := B' }, sending := q.sending.map A })
              hRows prep.row prep.row_mut .Acquiring rfl rfl
              (hu .Permitted) (prep.rows g' rows') }⟩ }⟩

/-- The application's call ending a socket's bootstrap permission
(`ToUdp::EndBootstrap`), handled as `rfc/udp`'s `endBootstrap`. -/
theorem end_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.EndBootstrap hd) out) (x, s', out)
      (∃ host', HostAnswer mem c q.host (.endBootstrap (handlePort ups hd)) (.bootstrap .ended) host'
        (x, out) s' { q with host := host' } ups n ∧ SameSendQueues mem s.rows s'.rows) := by
  have hu : ∀ j, handlePort (ups ++ [.answer (some (.Bootstrap hd .Ended), out)]) j = handlePort ups j :=
    fun j => by simp only [handlePort_append]
  have hnull : ∀ x ∈ q.host.bootstrap, x ≠ nullPort := by
    intro x hx he
    obtain ⟨i, si, hbat, rfl⟩ := (hs.boot.ports x).1 hx
    have hsi0 := hbat.bound
    apply hsi0
    exact UScalar.eq_of_val_eq (by simpa [nullPort, portOfSock] using congrArg (·.port) he)
  have hfilt0 : q.host.bootstrap.filter (fun x => x != nullPort) = q.host.bootstrap :=
    List.filter_eq_self.2 (fun x hx => by simpa using hnull x hx)
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows hd
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  rcases o with _ | s0
  · have hback := hRows.none_back s.rows hd back hrm
    have hh : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Bootstrap hd .Ended), s,
        { returns := ?_,
          after := ⟨q.host, { step := ?_, answer := rfl, sim := sim_ups hs hu }, SameSendQueues.refl hRows s.rows⟩ }⟩
    swap
    · rw [hh]
      show q.host = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    exact UdpEffect.call_end now out (by unfold Udp.end_bootstrap; simp [hrm, hback])
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.past s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  set s1 : Socket M P := { s0 with bootstrap := .Off } with hs1
  have hwrit := hRows.law.write s.rows hd s0 back hrm s1
  have hrows := hwrit.rows
  have hcall : Udp.call mem s now
      (.EndBootstrap hd) out = ok (some (.Bootstrap hd .Ended), { s with rows := back (some s1) }, out) := by
    exact UdpEffect.call_end now out (by unfold Udp.end_bootstrap; simp [hrm, hs1])
  by_cases hp0 : s0.port = 0#u16
  · have hh : handlePort ups hd = nullPort := by rw [(hg hd s0 hn hro).handle, ite_eq_left hp0]
    have hb0 : s0.bootstrap = .Off := by
      cases hb : s0.bootstrap with
      | Off => rfl
      | Acquiring => exact absurd hp0 (hs.boot.acquiring hd s0 hn hro hb).port_ne
    have hboot : BootOk mem c (back (some s1)) q.host.bootstrap n :=
      boot_replace hs.boot rfl hd s0 s1 hro hrows rfl (by rw [hb0]) rfl rfl
    refine ⟨_, _,
        { returns := hcall,
          after := ⟨{ q.host with bootstrap := q.host.bootstrap }, { step := ?_, answer := rfl, sim := ?_ }, SameSendQueues.write hRows hro hrm rfl⟩ }⟩
    · rw [hh]
      show _ = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    exact sim_set_boot hRows hs hro hrm .Off hboot hu
  · have hh : handlePort ups hd = portOfSock s0 := by rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    have hother : ∀ j sj, j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
        j ≠ hd → portOfSock sj ≠ portOfSock s0 := fun j sj hj hsj hsj0 e he =>
      hs.apart j hd sj s0 hj hn hsj hro hsj0 hp0 e (by rw [he]; exact overlaps_refl _)
    have hboot : BootOk mem c (back (some s1))
        (q.host.bootstrap.filter (fun x => x != portOfSock s0)) n :=
      boot_close hs.boot hd s0 s1 hro hrows rfl hother
        (fun p => by rw [List.mem_filter, bne_iff_ne])
    refine ⟨_, _,
        { returns := hcall,
          after := ⟨{ q.host with bootstrap := q.host.bootstrap.filter (fun x => x != portOfSock s0) },
            { step := by rw [hh]; rfl,
              answer := rfl,
              sim := ?_ }, SameSendQueues.write hRows hro hrm rfl⟩ }⟩
    exact sim_set_boot hRows hs hro hrm .Off hboot hu

end UdpLayerSim
