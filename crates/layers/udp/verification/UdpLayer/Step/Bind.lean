import UdpLayer.Effect.Call
import UdpLayer.Effect.Bind
import UdpLayer.Step.BindRow
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort

/-! # Bind keeps `Sim`

`bind_sim`: a bind the layer admits (a socket is free) is `rfc/udp`'s bind
rule, and keeps `Sim`; for port zero the ephemeral port it draws is the one
`rfc/udp`'s draw gives (`bind_ephemeral_sim`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

/-- Ephemeral bind (`req.port = 0`, RFC 6056 Algorithm 1) after address and
remote-port checks have passed. -/
private theorem bind_ephemeral_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (hp0 : req.port = 0#u16)
    (hloc : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (hrem : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.bind_ephemeral mem s req) (x, s')
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (some x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (some x, out)]) n g) := by
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hddef
  have hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
  obtain ⟨fo, hflo, hflm⟩ := find_free_row_loop_spec (X := X) mem s.rows n hR
    n.val 0#usize (by simp) (by simp)
  have hffr : Udp.find_free_row mem s = ok fo := by
    unfold Udp.find_free_row; simp [hs.count, hflo]
  have hreq0 : (bindOf req).port = 0 := by simp [bindOf, hp0]
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  rcases fo with _ | F
  · have hle := no_free_row_slotCount_le hs (fun j hj => hflm j (by simp) hj)
    refine ⟨.Bound (.Refused .TableFull) none, s,
        { returns := by unfold Udp.bind_ephemeral; simp [hffr],
          after := ⟨.refused .tableFull, q.host,
                  { step := ⟨⟨c.slotCount, rfl, hle⟩, hh.symm⟩,
                    answer := rfl,
                    sim := ?_ }, Or.inl rfl⟩ }⟩
    exact sim_ups hs (fun j => by rw [handlePort_append])
  · obtain ⟨-, hFn, hfree⟩ := hflm
    obtain ⟨s0, hs0, hs0p⟩ := hfree
    obtain ⟨rand, hrand⟩ : ∃ r, ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok r :=
      ⟨_, ephemeral_draw_eq _ _⟩
    have hrand_c : ephemeral_draw c.ephemeralKey s.ephemeral_binds = ok rand := by
      rw [← hs.ephemeral.1]; exact hrand
    have hd_eq : d = { rand := rand.val } :=
      ephemeralDrawOf_eq c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
        s.ephemeral_binds rand hs.ephemeral.2 hrand_c
    set eb1 : U64 := core.num.U64.wrapping_add s.ephemeral_binds 1#u64 with heb1
    have heb1_val : eb1.val = (q.ephemeralBinds + 1) % 2 ^ 64 := by
      have hwrap : eb1.val = (s.ephemeral_binds.val + 1) % 2 ^ 64 := by
        rw [heb1, core.num.U64.wrapping_add_val_eq]
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
        rw [hsz]
        rfl
      rw [hwrap, hs.ephemeral.2, Nat.mod_add_mod]
    obtain ⟨g0, hg0, hgn0, hperm0⟩ := hs.rows
    have hs_eb : Sim mem c ({ s with ephemeral_binds := eb1 } : Udp X M P R AD)
        { q with ephemeralBinds := q.ephemeralBinds + 1 } ups n :=
      (by
        refine sim_frame hs [.ephemeralBinds] [.ephemeralBinds] (by sim_same) (by sim_kept) ?_
        sim_rest
        case ephemeral => exact ⟨hs.ephemeral.1, heb1_val⟩)
    obtain ⟨po, hsel, heph, hpo⟩ := select_ephemeral_spec (X := X) mem hs_eb.count hs_eb.ports hR req rand
    have hreq_eq : ({ (bindOf req) with port := 0 } : Udp.Host.BindRequest) = bindOf req := by
      rcases req with ⟨addr, port, rem⟩
      simp only [bindOf] at *
      rw [hp0]; rfl
    rw [hreq_eq, ← hd_eq] at heph
    rcases po with _ | port
    · refine ⟨.Bound (.Refused .NoEphemeralPort) none, { s with ephemeral_binds := eb1 },
        { returns := by unfold Udp.bind_ephemeral; simp [hffr, hrand, lift, ← heb1, hsel],
          after := ⟨.refused .noEphemeralPort, q.host,
                { step := ⟨⟨hreq0, heph⟩, hh.symm⟩,
                  answer := rfl,
                  sim := ?_ }, Or.inl rfl⟩ }⟩
      simpa [Udp.Host.nextEphemeralBinds, hreq0] using
        sim_ups hs_eb (fun j => by rw [handlePort_append])
    · obtain ⟨hge, hpne0, hnc⟩ := hpo port rfl
      obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s.rows F
      have hro' := hrowAt.row
      have hrm := hrowAt.row_mut
      rw [hs0, Result.ok.injEq] at hro'; subst hro'
      have hsb := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 { req with port := port } hpne0
      obtain ⟨s2, hck, hcs2⟩ := check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
        { s0 with
          port := port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off } (hg0 F s0 hFn hs0).tx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
      have h2p := hcs2.port
      have h2a := hcs2.address
      have h2r := hcs2.remote
      have h2rx := hcs2.rx
      have h2b := hcs2.bootstrap
      have h2tx := hcs2.tx
      obtain ⟨hnotin, hsim', sends⟩ := sim_bind_free mem hRows hs rowView { req with port := port } out
        hpne0 hFn hs0 hs0p hrm hnc eb1 (q.ephemeralBinds + 1) heb1_val s2 h2p h2a h2r h2rx h2b hcs2.wait_v6 hcs2.tx_len
        (fun g' htx => by
          obtain ⟨s3, hck3, hcs3⟩ := check_source_row (c := c) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
            { s0 with
              port := port
              address := req.address
              checked4 := SourceCheck.Unchecked
              checked6 := SourceCheck.Unchecked
              remote := req.remote
              bootstrap := Bootstrap.Off } htx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
          have h3tx := hcs3.tx
          rw [hck, Result.ok.injEq] at hck3
          subst hck3
          exact h3tx)
      set chosen := ({ req with port := port } : fictionet_interface_datagrams_with_ports.BindRequest)
      have hbe : Udp.bind_ephemeral mem s req =
          ok (.Bound (.Bound (UdpBuild.receivePort port (address := req.address) (remote := req.remote))) (some F),
            { s with rows := back (some s2), ephemeral_binds := eb1 }) := by
        unfold Udp.bind_ephemeral
        dsimp only [chosen] at hsb
        simp [hffr, hrand, lift, ← heb1, hsel, hrm, hsb, hck]
      refine ⟨_, _,
          { returns := hbe,
            after := ⟨.bound (bindOf chosen).receivePort,
              { q.host with ports := (bindOf chosen).receivePort :: q.host.ports },
                    { step := ⟨UdpClause.bound_iff.mpr { address_held := hloc, remote_ok := hrem, fresh := hnotin, port := Or.inr { zero := hreq0, selected := ⟨port.val, rfl, heph⟩ } }, rfl⟩,
                      answer := rfl,
                      sim := ?_ }, ?_⟩ }⟩
      · simpa [Udp.Host.nextEphemeralBinds, hreq0, chosen] using hsim'
      · simpa [Udp.Host.nextEphemeralBinds, hreq0, chosen] using sends

/-- Any bind call (`admits := True`) is `rfc/udp`'s bind rule (`Step` on
`.bind`): refused for remote port zero (RFC 8085 5.1), for a local address not
belonging to the host (RFC 1122 4.1.5), for a family mismatch between local and
remote addresses, when every socket row is already bound (`TableFull`), when an
ephemeral bind finds no suitable port (`NoEphemeralPort`), or when an explicit
port overlaps an existing receive port (`InUse`); otherwise the receive port
created (ephemeral via RFC 6056 Algorithm 1 when `req.port = 0`, or explicit),
keeping `Sim`. -/
theorem bind_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (x, out)]) n g) := by
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hddef
  have hcall : ∀ x s', Udp.bind mem s req =
      ok (x, s') → Udp.call mem s now
        (.Bind req) out = ok (some x, s', out) := by
    intro x s' h; exact UdpEffect.call_bind now out h
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  -- Shared finish for an explicit nonzero port once the scan loop returns `(bo, oh, rt)`.
  have finish : ∀ (h0 : req.port ≠ 0#u16)
      (bo : fictionet_interface_datagrams_with_ports.BindOutcome) (oh : Option Usize) (rt : R),
      Udp.bind mem s req =
        ok (.Bound bo oh, { s with rows := rt }) →
      (∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c) →
      (∀ ra rp, (bindOf req).remote = some (ra, rp) →
        1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) →
      LoopOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst
        (fun s1 => Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6
          s.addresses)
        s.rows req 0#usize n (bo, oh, rt) →
      ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
        (∃ r host', HostAnswer mem c q.host
          (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
          (x, out) s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (x, out)]) n g) := by
    intro h0 bo oh rt hbind hloc hrem hm
    have hreq_ne0 : (bindOf req).port ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    cases hm with
    | clash j hcl =>
      have hj := hcl.below
      obtain ⟨sj, hsj, hpj, hoj⟩ := hcl.clash
      have hEq := hcl.refused
      cases hEq
      refine ⟨some (.Bound (.Refused .InUse) none), _,
          { returns := hcall _ _ hbind,
            after := ⟨.refused .inUse, q.host,
              { step := ⟨⟨portOfSock sj, (hs.ports _).2 ⟨j, sj, { lt := hj, row := hsj, bound := hpj }, rfl⟩, hoj⟩, hh.symm⟩,
                answer := rfl,
                sim := ?_ }, Or.inl rfl⟩ }⟩
      exact sim_ups hs (fun hd => by rw [handlePort_append])
    | full hnc hnofree hEq =>
      cases hEq
      have hle := no_free_row_slotCount_le hs hnofree
      refine ⟨some (.Bound (.Refused .TableFull) none), _,
          { returns := hcall _ _ hbind,
            after := ⟨.refused .tableFull, q.host, { step := ⟨⟨c.slotCount, rfl, hle⟩, hh.symm⟩, answer := rfl, sim := ?_ }, Or.inl rfl⟩ }⟩
      exact sim_ups hs (fun hd => by rw [handlePort_append])
    | binds hnc F w hlb =>
      have hrm0 := hlb.row
      have hb0 := hlb.bind
      have hck0 := hlb.check
      have hEq0 := hlb.result
      generalize w.sock = s0 at hrm0 hb0
      generalize w.back = back at hrm0 hEq0
      generalize w.outcome = o at hb0 hEq0
      generalize w.bound = s1 at hb0 hck0
      generalize w.checked = s2 at hck0 hEq0
      have hFn : F.val < n.val := hlb.below
      have hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows F = ok (some s0, back) := hrm0
      have hb : Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 req = ok (o, s1) := hb0
      have hck : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6 s.addresses = ok s2 :=
        hck0
      have hEq : (bo, oh, rt) = (o, some F, back (some s2)) := hEq0
      cases hEq
      rw [socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 req h0, Result.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨s0', hs0, hp0⟩ := hlb.free
      obtain ⟨o', back', hrowAt⟩ := hRows.law.agree s.rows F
      have hro := hrowAt.row
      have hrm' := hrowAt.row_mut
      rw [hrm, Result.ok.injEq, Prod.mk.injEq] at hrm'
      obtain ⟨rfl, -⟩ := hrm'
      rw [hs0, Result.ok.injEq, Option.some.injEq] at hro; subst s0'
      have hrow0 := (hs.rows.choose_spec.1 F s0 hFn hs0).tx
      obtain ⟨s3, hck3, hcs3⟩ := check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
        { s0 with
          port := req.port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off } hrow0 mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
      have h3p := hcs3.port
      have h3a := hcs3.address
      have h3r := hcs3.remote
      have h3rx := hcs3.rx
      have h3b := hcs3.bootstrap
      rw [hck, Result.ok.injEq] at hck3
      subst hck3
      obtain ⟨hnotin, hsim', sends⟩ := sim_bind_free mem hRows hs rowView req out h0 hFn hs0 hp0 hrm
        (fun j hj => hnc j (by simp) hj) s.ephemeral_binds q.ephemeralBinds hs.ephemeral.2 s2 h3p h3a h3r
        h3rx h3b hcs3.wait_v6 hcs3.tx_len (fun g' htx => by
          obtain ⟨s4, hck4, hcs4⟩ := check_source_row (c := c) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
            { s0 with
              port := req.port
              address := req.address
              checked4 := SourceCheck.Unchecked
              checked6 := SourceCheck.Unchecked
              remote := req.remote
              bootstrap := Bootstrap.Off } htx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
          have h4tx := hcs4.tx
          rw [hck, Result.ok.injEq] at hck4
          subst hck4
          exact h4tx)
      refine ⟨_, _,
          { returns := hcall _ _ hbind,
            after := ⟨.bound (bindOf req).receivePort,
              { q.host with ports := (bindOf req).receivePort :: q.host.ports },
                    { step := ⟨UdpClause.bound_iff.mpr { address_held := hloc, remote_ok := hrem, fresh := hnotin, port := Or.inl ⟨rfl, (by simp [bindOf, Udp.Host.BindRequest.receivePort]; scalar_tac)⟩ }, rfl⟩,
                      answer := rfl,
                      sim := ?_ }, ?_⟩ }⟩
      · simpa [Udp.Host.nextEphemeralBinds, hreq_ne0] using hsim'
      · simpa [Udp.Host.nextEphemeralBinds, hreq_ne0] using sends
  have hchkAll : ∀ (rq : fictionet_interface_datagrams_with_ports.BindRequest), rq.port ≠ 0#u16 →
      ∀ F s0, F.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 rq = ok (o, s1) →
        ∃ s2, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
          mem.AddressListInst s1 s.source4 s.source6 s.addresses = ok s2 := by
    intro rq hrq F s0 hF hs0 _ o s1 hb
    rw [socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 rq hrq, Result.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨s2, hck, -⟩ := check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
      { s0 with
        port := rq.port
        address := rq.address
        checked4 := SourceCheck.Unchecked
        checked6 := SourceCheck.Unchecked
        remote := rq.remote
        bootstrap := Bootstrap.Off } (hs.rows.choose_spec.1 F s0 hF hs0).tx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
    exact ⟨s2, hck⟩
  have owned := fun a => own_spec (X := X) mem hcfg hs.config.source4 hs.config.source6 hs.config.addresses a
  have run := bind_spec mem hRows s req hs.count (fun a _ => let ⟨b, own, _⟩ := owned a; ⟨b, own⟩)
    (fun F s0 inside slot free o s1 bound => by
      by_cases h0 : req.port = 0#u16
      · obtain ⟨rfl, rfl⟩ := socket_bind_zero h0 bound
        obtain ⟨s2, check, -⟩ := check_source_row _ _ _ _ hM s1 (hs.rows.choose_spec.1 F s1 inside slot).tx
          mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
        exact ⟨s2, check⟩
      · exact hchkAll req h0 F s0 inside slot free o s1 bound)
  have held : BindAdmitted mem s req → ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c := by
    intro admitted a address
    obtain ⟨la, asked, rfl⟩ := Option.map_eq_some_iff.1 address
    obtain ⟨b, own, iff⟩ := owned la
    exact iff.1 (Library.ok_inj (own.symm.trans (admitted.held la asked)))
  have remotes : BindAdmitted mem s req → ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true := by
    intro admitted ra rp remote
    obtain ⟨⟨a, p⟩, peer, e⟩ := Option.map_eq_some_iff.1 remote
    cases e
    have some_ : p.val ≠ 0 := fun h => admitted.remote a p peer (UScalar.eq_of_val_eq h)
    refine ⟨by change 1 ≤ p.val; omega, by scalar_tac, fun la address => ?_⟩
    obtain ⟨la, asked, rfl⟩ := Option.map_eq_some_iff.1 address
    exact admitted.family la a p asked peer
  generalize called : Udp.bind mem s req = answer at run
  cases run with
  | port_zero ra remote =>
    exact ⟨some (.Bound (.Refused .PortZero) none), s,
      { returns := hcall _ _ called,
        after := ⟨.refused .portZero, q.host,
          { step := ⟨Or.inr ⟨toAddress ra, by simp [bindOf, remoteOf, remote]⟩, hh.symm⟩,
            answer := rfl,
            sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
  | not_local a address other =>
    obtain ⟨b, own, iff⟩ := owned a
    obtain rfl := Library.ok_inj (own.symm.trans other)
    exact ⟨some (.Bound (.Refused .NotLocal) none), s,
      { returns := hcall _ _ called,
        after := ⟨.refused .notLocal, q.host,
          { step := ⟨⟨toAddress a, by simp [bindOf, address], fun h => by cases iff.2 h⟩, hh.symm⟩,
            answer := rfl,
            sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
  | mismatch a ra rp address remote differ =>
    exact ⟨some (.Bound (.Refused .FamilyMismatch) none), s,
      { returns := hcall _ _ called,
        after := ⟨.refused .familyMismatch, q.host,
          { step := ⟨UdpClause.bind_familyMismatch_iff.mpr ⟨toAddress a, toAddress ra, rp.val,
              { address := by simp [bindOf, address], remote := by simp [bindOf, remoteOf, remote],
                differ := differ }⟩, hh.symm⟩,
            answer := rfl,
            sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
  | ephemeral admitted zero =>
    obtain ⟨x, s', out_⟩ := bind_ephemeral_sim mem hM hRows hs rowView req out zero (held admitted) (remotes admitted)
    exact ⟨some x, s', { out_ with returns := hcall _ _ (called.trans out_.returns) }⟩
  | explicit admitted some_ scan =>
    exact finish some_ _ _ _ called (held admitted) (remotes admitted) scan

theorem bind_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨x, next, result⟩ := bind_sim_from_rows mem hM hRows hcfg hs now view req out
  obtain ⟨r, host, effect, _⟩ := result.after
  exact ⟨x, next, result.returns, r, host, effect⟩

end UdpLayerSim
