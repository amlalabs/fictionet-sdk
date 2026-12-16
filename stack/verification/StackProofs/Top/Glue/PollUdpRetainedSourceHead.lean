import StackProofs.Top.Glue.PollUdpRetainedSourceNative
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.Unsendable

/-! Standalone head-selection primitive, native source/wait predicates,
downstream `emit`/`unsent`/`deferred` outcomes, and `RetainedCheckSourcesReceipt`
selection bridge for retained queued UDP sends after `Udp.check_sources`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceHead

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
abbrev uRowsCont (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

abbrev udpPrepare (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem
abbrev udpEmit (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
abbrev udpUnsent (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem
abbrev udpDeferred (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem
abbrev udpPull (mem : memory.Memory UM U P Rows Addr) :=
  (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem).pull

/-- Standalone head-selection primitive decoupled from the post-drain frame:
a state `s0` with free report slot (`send_error = none`) whose native sender
selection at `now` yields `(s, some at_)` at a non-empty socket row carrying a
`RetainedSendEntry` under target configuration `cNew`. -/
structure RetainedSelectedHead (mem : memory.Memory UM U P Rows Addr)
    (cOld cNew : Cfg) (s0 s : UdpState) (n at_ : Usize) (now : U64)
    (sock : Socket U P) (m' : Meta) (rest : List Meta)
    (met : Slice Meta) (pay : Slice U8) (ps : Udp.Host.PendingSend) : Prop where
  sendError0 : s0.send_error = none
  sendError : s.send_error = none
  config : SimConfig mem cNew s.source4 s.source6 s.size4_max s.size6_max
    s.addresses s.send_error s.send_error_at
  bootMode : s.bootstrap.mode = cNew.boot
  memBoot : mem.BOOTSTRAP = ok cNew.boot
  count : (uRowsCont mem).count s.rows = ok n
  atLt : at_.val < n.val
  rowAt : (uRowsCont mem).row s.rows at_ = ok (some sock)
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m' :: rest) met pay
  entry : ∃ m, RetainedSendEntry cOld cNew pay.val m m' ps
  select : (if s0.deferred_at = core.num.U64.MAX then do
      let at1 ← Udp.next_sender mem s0
      ok (s0, at1)
    else do
      let (at1, u2) ← Udp.next_sender_maybe_deferred mem s0 now
      ok (u2, at1)) = ok (s, some at_)

private theorem v4_ne_zero_of_zero_false {u : Std.Array U8 4#usize}
    (h : (toAddress (.V4 u)).zero = false) : core.num.U32.from_be_bytes u ≠ 0#u32 := by
  intro h0
  have hbytes : u = core.num.U32.to_be_bytes 0#u32 := by rw [← h0, to_from_u32]
  rw [hbytes] at h
  have h0b : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  have hz : (toAddress (.V4 (core.num.U32.to_be_bytes 0#u32))).zero = true := by
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
  rw [hz] at h; cases h

private theorem v6_ne_zero_of_zero_false {u : Std.Array U8 16#usize}
    (h : (toAddress (.V6 u)).zero = false) : core.num.U128.from_be_bytes u ≠ 0#u128 := by
  intro h0
  have hbytes : u = core.num.U128.to_be_bytes 0#u128 := by rw [← h0, to_from_u128]
  rw [hbytes] at h
  have h0b : (core.num.U128.to_be_bytes 0#u128).val = List.replicate 16 0#u8 := by
    rw [CodecMeaning.u128_to_be_bytes]; decide
  have hz : (toAddress (.V6 (core.num.U128.to_be_bytes 0#u128))).zero = true := by
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
  rw [hz] at h; cases h

/-- A named nonzero source passes the literal native `unspecified` test. -/
theorem udp_unspecified_false_of_nonzero {address : fictionet_core.addresses.Address}
    (nonzero : (toAddress address).zero = false) :
    fictionet_layer_udp.unspecified address = ok false := by
  cases address with
  | V4 bytes =>
    simp [fictionet_layer_udp.unspecified, lift, v4_ne_zero_of_zero_false nonzero]
  | V6 bytes =>
    simp [fictionet_layer_udp.unspecified, lift, v6_ne_zero_of_zero_false nonzero]

/-- The native refusal guard reads the queued address and its family. -/
theorem udp_namedOf_of_nonzero {m : Meta}
    (family : same_family m.local m.remote = ok true)
    (nonzero : (toAddress m.local).zero = false) :
    namedOf m = true := by
  obtain ⟨_, _, familyRead, zeroRead, namedRead⟩ := named_reads m
  have familyValue := Library.ok_inj (familyRead.symm.trans family)
  have zeroValue := Library.ok_inj (zeroRead.symm.trans (udp_unspecified_false_of_nonzero nonzero))
  rw [familyValue, zeroValue] at namedRead
  exact namedRead.symm

/-- Native `Udp.awaits_source` is unconditionally `ok false` for every nonzero
local address, regardless of `fits_family` or current interface addresses. -/
theorem awaits_source_false_of_nonzero (mem : memory.Memory UM U P Rows Addr)
    (s : UdpState) {m' : Meta} (hNz : (toAddress m'.local).zero = false) :
    Udp.awaits_source mem s m' = ok false := by
  obtain ⟨f, hf, _⟩ := fits_family_ok m'.remote m'.len s.size4_max s.size6_max
  unfold Udp.awaits_source
  rcases hl : m'.local with u | u <;> rcases hr : m'.remote with v | v <;> rw [hr] at hf
  · have hne := v4_ne_zero_of_zero_false (by rwa [hl] at hNz)
    simp [lift, hne, hf]
  · simp [hf]
  · simp [hf]
  · have hne := v6_ne_zero_of_zero_false (by rwa [hl] at hNz)
    simp [lift, hne, hf]

/-- Native `Udp.held_source` is unconditionally `ok false` whenever
`UdpEffect.checkOf` returns `.Unchecked`, even when `fits_family` is `true`. -/
theorem held_source_false_of_unchecked (mem : memory.Memory UM U P Rows Addr)
    (s : UdpState) {m' : Meta} {a : UdpEffect.AddressLists}
    (hA : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (hUnchk : UdpEffect.checkOf s.source4 s.source6 a m'.local = .Unchecked) :
    Udp.held_source mem s m' = ok false := by
  obtain ⟨b, hb⟩ := UdpQueue.same_family_total m'.local m'.remote
  have hsc := UdpEffect.check_eq hA s.source4 s.source6 m'.local
  obtain ⟨f, hf, _⟩ := fits_family_ok m'.remote m'.len s.size4_max s.size6_max
  unfold Udp.held_source
  simp [hb, hsc, hUnchk, hf]

private theorem socket_check_source_of_view (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (hv : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (s4 : U32) (s6 : U128) (ad : Addr) (a : UdpEffect.AddressLists)
    (reads : UdpEffect.ReadsAs mem.AddressListInst ad a) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad = ok sock' := by
  obtain ⟨q', _, _, hcs⟩ := check_sources_view
    mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    mem.AddressListInst hM hv s4 s6 ad a reads
  cases ha : sock.address with
  | none =>
    let sOut : Socket U P :=
      { sock with
        address := none,
        checked4 := UdpEffect.checkOf s4 s6 a (.V4 (Array.repeat 4#usize 0#u8)),
        checked6 := UdpEffect.checkOf s4 s6 a (.V6 (Array.repeat 16#usize 0#u8)),
        tx := q' }
    exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hcs.call, sOut]⟩
  | some addr =>
    cases addr with
    | V4 o =>
      let sOut : Socket U P :=
        { sock with
          checked4 := UdpEffect.checkOf s4 s6 a (.V4 o),
          checked6 := .Unchecked,
          tx := q' }
      exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hcs.call, sOut]⟩
    | V6 o =>
      let sOut : Socket U P :=
        { sock with
          checked4 := .Unchecked,
          checked6 := UdpEffect.checkOf s4 s6 a (.V6 o),
          tx := q' }
      exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hcs.call, sOut]⟩

private theorem sameIp_of_same_family {l r : fictionet_core.addresses.Address}
    (hfam : same_family l r = ok true) : ∃ A : Udp.IpAddrs, SameIp l r A := by
  cases l with
  | V4 s =>
    cases r with
    | V4 d =>
      exact ⟨Udp.IpAddrs.v4 (octs s.val) (octs d.val)
        (by rw [octs_length]; exact s.property) (by rw [octs_length]; exact d.property), rfl, rfl⟩
    | V6 _ => simp [same_family] at hfam
  | V6 s =>
    cases r with
    | V4 _ => simp [same_family] at hfam
    | V6 d =>
      exact ⟨Udp.IpAddrs.v6 (octs s.val) (octs d.val)
        (by rw [octs_length]; exact s.property) (by rw [octs_length]; exact d.property), rfl, rfl⟩

/-- Any active bootstrap send (`bootSendOf .Acquiring = true`) is same-family. -/
theorem same_family_of_bootSend {l r : fictionet_core.addresses.Address}
    (hb : bootSendOf .Acquiring l r = true) : same_family l r = ok true := by
  cases l <;> cases r <;> simp [bootSendOf, same_family] at hb ⊢

/-- A retained head keeps the address family established by its original admission. -/
theorem RetainedSelectedHead.sameFamily {mem : memory.Memory UM U P Rows Addr}
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps) :
    same_family m'.local m'.remote = ok true := by
  obtain ⟨_, entry⟩ := h.entry
  cases entry.status with
  | bootstrapActive _ _ boot _ => exact same_family_of_bootSend boot.boot_send
  | bootstrapRevoked _ _ revoked _ => exact same_family_of_bootSend revoked.boot.boot_send
  | ordinaryHeldCurrent _ _ _ family _ _ _ _ => exact family
  | ordinaryHeldImplicitDrift _ _ _ family _ _ _ _ _ _ => exact family
  | ordinaryLost _ _ _ family _ _ _ _ => exact family

/-- Popping the head of a `RetainedSelectedHead` via `Udp.refuse` and rechecking
the socket row via `Socket.check_source` always succeeds under `Lawful` and
`RowsOk`. -/
theorem drop_and_recheck_head (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps) :
    ∃ (back back2 : Option (Socket U P) → Rows) (q' : Queue U P) (sock'' : Socket U P),
      (uRowsCont mem).row_mut s.rows at_ = ok (some sock, back) ∧
      Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        sock.tx = ok q' ∧
      Udp.refuse mem s at_ = ok { s with rows := back (some { sock with tx := q', wait_v6 := .None }) } ∧
      (uRowsCont mem).row_mut (back (some { sock with tx := q', wait_v6 := .None })) at_ =
        ok (some { sock with tx := q', wait_v6 := .None }, back2) ∧
      Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst { sock with tx := q', wait_v6 := .None } s.source4 s.source6 s.addresses = ok sock'' := by
  obtain ⟨o1, back, hrowAt⟩ := hRows.law.agree s.rows at_
  have hr1 := hrowAt.row; rw [h.rowAt, Result.ok.injEq] at hr1; subst hr1
  obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  have href := refuse_spec mem s at_ sock back hrowAt.row_mut q' hpop
  obtain ⟨o2, back2, hrowAt2⟩ := hRows.law.agree (back (some { sock with tx := q', wait_v6 := .None })) at_
  have hrow2 : (uRowsCont mem).row (back (some { sock with tx := q', wait_v6 := .None })) at_ =
      ok (some { sock with tx := q', wait_v6 := .None }) := by
    rw [(hRows.law.write s.rows at_ sock back hrowAt.row_mut _).rows]; simp
  have hr2 := hrowAt2.row; rw [hrow2, Result.ok.injEq] at hr2; subst hr2
  obtain ⟨sock'', hck⟩ := socket_check_source_of_view mem hM
    (sock := { sock with tx := q', wait_v6 := .None }) hv' s.source4 s.source6
    s.addresses cNew.addrs h.config.addresses
  exact ⟨back, back2, q', sock'', hrowAt.row_mut, hpop, href, hrowAt2.row_mut, hck⟩

/-- Downstream `Layer.emit`, `Layer.unsent`, and `Layer.deferred` outcomes from
a prepared `RetainedSelectedHead` (`sPrep = { s with chosen := at_ }`), preserving
the historical source address `m'.local` (never replaced by a new default) for
ordinary held sends as well as `0.0.0.0` for active bootstrap sends. -/
theorem retained_prepared_downstream_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
    (hFam : same_family m'.local m'.remote = ok true)
    (hFirstBoots : ∃ bt : Bool,
      Udp.first_boots mem { s with chosen := core.num.Usize.MAX } at_ = ok bt ∧
      (if bt then ok m'.local else resolved m'.local s.source4 s.source6) = ok m'.local) :
    let sPrep : UdpState := { s with chosen := at_ }
    (∀ (out : Slice U8), out.length = 8 + m'.len.val →
      ∃ (sEmit : UdpState) (out' : Slice U8) (A : Udp.IpAddrs),
        udpEmit mem sPrep now out = ok (sEmit, out') ∧
        SameIp m'.local m'.remote A ∧
        out'.length = 8 + m'.len.val ∧
        octs out'.val = Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩
          (Udp.transmittedChecksum (Udp.computedChecksum A
            (Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ 0))) ∧
        sEmit.chosen = core.num.Usize.MAX ∧
        sEmit.send_error = s.send_error) ∧
    (∀ (why : Nr), ∃ sUnsent : UdpState,
      udpUnsent mem sPrep now why = ok sUnsent ∧
      sUnsent.chosen = core.num.Usize.MAX ∧
      sUnsent.send_error = some why ∧
      sUnsent.send_error_at = at_) ∧
    (now.val < U64.max → ∃ sDef : UdpState,
      udpDeferred mem sPrep now = ok sDef ∧
      sDef.chosen = core.num.Usize.MAX ∧
      sDef.deferred_at = now ∧
      (uRowsCont mem).row sDef.rows at_ = ok (some { sock with deferred := true }) ∧
      (∀ i, i ≠ at_ → (uRowsCont mem).row sDef.rows i = (uRowsCont mem).row s.rows i)) := by
  intro sPrep
  obtain ⟨mHist, ent⟩ := h.entry
  obtain ⟨o0, hEnt0, hSp0, _, _, _⟩ := ent.outbound
  have hSpEq : o.srcPort = o0.srcPort := (Entry.Outbound.inj (hEnt.symm.trans hEnt0)).1
  have hSp : o.srcPort.val = ps.request.srcPort := by rw [hSpEq]; exact hSp0
  obtain ⟨o1, back, hrowAt⟩ := hRows.law.agree s.rows at_
  have hr1 := hrowAt.row; rw [h.rowAt, Result.ok.injEq] at hr1; subst hr1
  obtain ⟨q', hpop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  obtain ⟨t1, ht1, _⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by
    have := n.hBounds; have := h.atLt; scalar_tac))
  have hne : sock.tx.len ≠ 0#usize := by
    intro h0; have := h.view.len; rw [h0] at this; simp at this
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  refine ⟨?_, ?_, ?_⟩
  · intro out hout
    have hfit : m'.offset.val + m'.len.val ≤ pay.length :=
      UdpRing.layout_bounds h.view.layout (UdpQueue.run m') (List.mem_map.2 ⟨m', List.mem_cons_self, rfl⟩)
    have hfit' : m'.offset.val + m'.len.val ≤ pay.val.length := hfit
    have hst' : sock.tx.start.val < met.length := h.view.start
    have h0 := h.view.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hst', List.getElem?_eq_getElem hst', Option.some.injEq] at h0
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨d, hd_ok, hdv⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx met pay h.view.hmeta h.view.hpay
      hne hst' (by rw [h0]; exact hfit) (by rw [h0]; simp [UdpQueue.options_eq, UdpQueue.optionsOf, hEnt])
    rw [h0] at hdv
    have hdl : d.length = m'.len.val := by
      show d.val.length = _; rw [hdv]; simp only [List.length_take, List.length_drop]; omega
    obtain ⟨A, hA⟩ := sameIp_of_same_family hFam
    obtain ⟨x, hx, hsame⟩ := udp_addresses_spec m'.local m'.remote A hA
    have hsmall : m'.len.val + 8 ≤ Udp.maxLength := ent.fits
    obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m'.len) (by
      simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
    have hHv : HEADER.val = 8 := UdpLayerSend.header_val
    have hlenVal : lenU.val = 8 + m'.len.val := by rw [hlenUv, hHv]
    have hlenOut : Slice.len out = lenU := UScalar.eq_of_val_eq (by rw [slice_len_val, hout, hlenVal])
    obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc x A hsame o.srcPort m'.port lenU d out
      (by omega) (by rw [hout, hlenVal]) (by simp only [Udp.maxLength] at hsmall; omega)
    obtain ⟨bt, hfb, hloc⟩ := hFirstBoots
    let wait := match m'.remote with | .V4 _ => sock.wait_v6 | .V6 _ => WaitV6.None
    let sEmit : UdpState :=
      { s with
          rows := back (some { sock with tx := q', wait_v6 := wait }),
          turn := t1,
          chosen := core.num.Usize.MAX }
    have hemit : udpEmit mem sPrep now out = ok (sEmit, bcs.out2) := by
      unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      cases hremote : m'.remote <;> cases haddr : m'.local <;>
        simp only [hremote, haddr, udp_addresses, Result.ok.injEq, Option.some.injEq] at hx <;>
        try contradiction
      all_goals
        rw [haddr] at hloc
        simp [sPrep, sEmit, lift, hfb, hloc, hrowAt.row_mut, hfr, hlenU, hlenOut, hEnt, hx,
          hbcs.begin_ok, hd_ok, hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok,
          UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hpop, ht1, hremote, haddr, wait]
    have hout2_eq : octs bcs.out2.val = Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ 0))) := by
      have hLay := hbcs.octets; rw [hdv] at hLay
      have hdgram : (⟨o.srcPort.val, m'.port.val, octs ((pay.val.drop m'.offset.val).take m'.len.val)⟩ :
          Udp.Datagram) = ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ := by
        rw [hSp, ent.dst_port]; exact congrArg (Udp.Datagram.mk _ _) ent.data
      rw [hLay, hdgram]
    have hout2_len : bcs.out2.length = 8 + m'.len.val := by
      show bcs.out2.val.length = _
      have hdataLen : ps.request.data.length = m'.len.val := by
        rw [← ent.data, octs_length, octetsOf, List.length_take, List.length_drop]; omega
      rw [← octs_length, hout2_eq, Udp.layout_eq, List.length_append, Udp.length_headerBytes, hdataLen]; rfl
    exact ⟨sEmit, bcs.out2, A, hemit, hA, hout2_len, hout2_eq, rfl, rfl⟩
  · intro why
    have href := refuse_spec mem ({ s with chosen := core.num.Usize.MAX } : UdpState) at_ sock back
      hrowAt.row_mut q' hpop
    let sUnsent : UdpState :=
      { s with
          rows := back (some { sock with tx := q', wait_v6 := .None }),
          turn := t1,
          chosen := core.num.Usize.MAX,
          send_error := some why,
          send_error_at := at_ }
    refine ⟨sUnsent, ?_, rfl, rfl, rfl⟩
    unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    simp [sPrep, sUnsent, href, ht1]
  · intro hnowLt
    have hcond : ((at_ < n) && (now < core.num.U64.MAX)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hm : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
      exact ⟨h.atLt, by show now.val < core.num.U64.MAX.val; omega⟩
    have hwrit := hRows.law.write s.rows at_ sock back hrowAt.row_mut { sock with deferred := true }
    let sDef : UdpState :=
      { s with
          rows := back (some { sock with deferred := true }),
          turn := if t1 < n then t1 else 0#usize,
          chosen := core.num.Usize.MAX,
          deferred_at := now }
    refine ⟨sDef, ?_, rfl, rfl, by rw [hwrit.rows]; simp, fun i hne => by rw [hwrit.rows, ite_eq_right hne]⟩
    unfold udpDeferred Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen
    simp only [sPrep, h.count, bind_ok, hcond, ↓reduceIte, hrowAt.row_mut, ht1]
    by_cases htl : t1 < n <;> simp [sDef, htl]

private theorem reach_mod (a n i : Nat) (hi : i < n) :
    ∃ k, k < n ∧ (a + k) % n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hr : a % n < n := Nat.mod_lt a hn
  refine ⟨(i + n - a % n) % n, Nat.mod_lt _ hn, ?_⟩
  have h1 : a % n + (i + n - a % n) = i + n := by omega
  calc (a + (i + n - a % n) % n) % n
      = (a % n + (i + n - a % n) % n) % n := by rw [Nat.add_mod, Nat.mod_mod]
    _ = ((a % n) % n + (i + n - a % n) % n) % n := by rw [Nat.mod_mod]
    _ = (a % n + (i + n - a % n)) % n := by rw [← Nat.add_mod]
    _ = i := by rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem clear_deferred_raw (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem)) {s : UdpState} {n : Usize}
    (hCnt : (uRowsCont mem).count s.rows = ok n) :
    ∃ rows', Udp.clear_deferred mem s = ok { s with rows := rows', deferred_at := core.num.U64.MAX } ∧
      ClearDeferredLoopOut mem s.rows n 0#usize rows' := by
  obtain ⟨rows', hcl⟩ := clear_deferred_loop_spec mem hRows n n.val 0#usize s.rows
    (by simp) (by simp) hCnt
  refine ⟨rows', ?_, hcl⟩
  unfold Udp.clear_deferred
  simp [hCnt, hcl.loop]

private theorem next_sender_raw (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem)) {s : UdpState} {n : Usize}
    (hCnt : (uRowsCont mem).count s.rows = ok n) :
    ∃ r : Option Usize, Udp.next_sender mem s = ok r ∧
      match r with
      | some at_ => at_.val < n.val ∧ ∃ sock, (uRowsCont mem).row s.rows at_ = ok (some sock) ∧
          sock.tx.len ≠ 0#usize
      | none => ∀ i sock, i.val < n.val → (uRowsCont mem).row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize := by
  have hrow : ∀ i, ∃ o, (uRowsCont mem).row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hA⟩ := hRows.law.agree s.rows i; exact ⟨o, hA.row⟩
  set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := UM) mem s.rows n a0.val
    hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]; rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  have hns : Udp.next_sender mem s = ok r := by
    unfold Udp.next_sender; simp only [hCnt, bind_ok]
    rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok]
    exact hr
  refine ⟨r, hns, ?_⟩
  rcases r with _ | at_
  · intro i sock hi hsi
    obtain ⟨k, hk, hkv⟩ := reach_mod a0.val n.val i.val hi
    exact hm k (by simp) hk i hkv.symm sock hsi
  · exact ⟨hm.below, hm.queued⟩

/-- Direct bridge from `RetainedCheckSourcesReceipt` (`s'.send_error = none`) at
any timestamp `now`: native sender selection succeeds without `Sim cNew`, and
either every row is empty or deferred at `now`, or it selects a non-empty row
packaged as a `RetainedSelectedHead` with its exact tagged and RFC queue
position. -/
theorem retainedCheckSourcesReceipt_select_head_position (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hErr : s'.send_error = none) (now : U64) :
    ∃ (s1 : UdpState) (r : Option Usize),
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, r) ∧
      match r with
      | none =>
          ∀ i sock, i.val < n.val → (uRowsCont mem).row s1.rows i = ok (some sock) →
            sock.tx.len = 0#usize ∨
              (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
      | some at_ =>
          ∃ sock m' rest met pay ps,
            RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
            (pendingAtRow at_ tagged).head? = some ps ∧
            ∃ pre post, tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
              q.udp.sending = pre.map (fun entry => entry.2.taken) ++
                ps.taken :: post.map (fun entry => entry.2.taken) := by
  have mkHead : ∀ (s1 : UdpState) (at_ : Usize) (sock1 : Socket U P),
      s1.send_error = none →
      SimConfig mem cNew s1.source4 s1.source6 s1.size4_max s1.size6_max s1.addresses s1.send_error s1.send_error_at →
      s1.bootstrap.mode = cNew.boot → (uRowsCont mem).count s1.rows = ok n →
      at_.val < n.val → (uRowsCont mem).row s1.rows at_ = ok (some sock1) → sock1.tx.len ≠ 0#usize →
      (∃ sock', (uRowsCont mem).row s'.rows at_ = ok (some sock') ∧ sock1.tx = sock'.tx) →
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, some at_) →
      ∃ sock m' rest met pay ps,
        RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
        (pendingAtRow at_ tagged).head? = some ps ∧
        ∃ pre post, tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
          q.udp.sending = pre.map (fun entry => entry.2.taken) ++
            ps.taken :: post.map (fun entry => entry.2.taken) := by
    intro s1 at_ sock1 hse1 hcfg1 hbm1 hcnt1 hatLt hrow1 hne ⟨sock', hrow', htxEq⟩ hsel
    obtain ⟨sock0, _, hrc⟩ := rec.rowSome at_ sock' hatLt hrow'
    obtain ⟨es, es', met, met', pay, _, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
    have hPos : 0 < (pendingAtRow at_ tagged).length := by
      have := hV'.len; rw [← htxEq] at this; rw [hL2] at this; scalar_tac
    cases es with
    | nil => rw [← hL1] at hPos; simp at hPos
    | cons m0 rest0 =>
      cases es' with
      | nil => rw [← hL2] at hPos; simp at hPos
      | cons m0' rest0' =>
        have hEnt0 := hEntries 0 (by simp) (by simp) hPos
        simp only [List.getElem_cons_zero] at hEnt0
        let ps := (pendingAtRow at_ tagged)[0]'hPos
        have hHead : (pendingAtRow at_ tagged).head? = some ps := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos]
        obtain ⟨pre, post, hTag, hEarlier, _⟩ := pendingAtRow_head_position hHead
        refine ⟨sock1, m0', rest0', met', pay, ps,
          ⟨hErr, hse1, hcfg1, hbm1, rec.boot.mode, hcnt1, hatLt, hrow1, by rw [htxEq]; exact hV',
            ⟨m0, hEnt0⟩, hsel⟩, hHead, pre, post, hTag, hEarlier, ?_⟩
        rw [← rec.agrees, ← rec.queueMap, hTag]
        simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
  by_cases hdef : s'.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hns, hfound⟩ := next_sender_raw mem hRows rec.count
    have hsel : (if s'.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s'; ok (s', at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now; ok (u2, at1)) = ok (s', r) := by
      simp [hdef, hns]
    refine ⟨s', r, hsel, ?_⟩
    rcases r with _ | at_
    · intro i sock hi hsi; exact Or.inl (hfound i sock hi hsi)
    · obtain ⟨hatLt, sock1, hrow1, hne⟩ := hfound
      exact mkHead s' at_ sock1 hErr rec.config rec.bootstrapMode rec.count hatLt hrow1 hne ⟨sock1, hrow1, rfl⟩ hsel
  · by_cases hnow : now = s'.deferred_at
    · have hrow : ∀ i, ∃ o, (uRowsCont mem).row s'.rows i = ok o := fun i => by
        obtain ⟨o, _, hA⟩ := hRows.law.agree s'.rows i; exact ⟨o, hA.row⟩
      set a0 : Usize := if s'.turn < n then s'.turn else 0#usize with ha0
      obtain ⟨r, hr, hm⟩ := next_sender_deferred_loop_spec (X := UM) mem
        s'.rows n a0.val hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
          simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
          rw [Nat.mod_eq_of_lt]; rw [ha0]; split
          · scalar_tac
          · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
      have hnsd : Udp.next_sender_deferred mem s' = ok r := by
        unfold Udp.next_sender_deferred; simp only [rec.count, bind_ok]
        rw [show (if s'.turn < n then ok s'.turn else ok 0#usize : Result Usize) = ok a0 by
          rw [ha0]; split <;> rfl, bind_ok]
        exact hr
      have hbne : (now != s'.deferred_at) = false := by simp [hnow]
      have hsel : (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'; ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now; ok (u2, at1)) = ok (s', r) := by
        simp only [hdef, ↓reduceIte]; unfold Udp.next_sender_maybe_deferred; simp [hbne, hnsd]
      refine ⟨s', r, hsel, ?_⟩
      rcases r with _ | at_
      · intro i sock hi hsi
        obtain ⟨k, hk, hkv⟩ := reach_mod a0.val n.val i.val hi
        rcases hm k (by simp) hk i hkv.symm sock hsi with h0 | hd
        · exact Or.inl h0
        · exact Or.inr ⟨hnow.symm, hdef, hd⟩
      · obtain ⟨hatLt, sock1, hrow1, hne, _⟩ := hm
        exact mkHead s' at_ sock1 hErr rec.config rec.bootstrapMode rec.count hatLt hrow1 hne ⟨sock1, hrow1, rfl⟩ hsel
    · obtain ⟨rows1, hcd, hcl⟩ := clear_deferred_raw mem hRows rec.count
      let s1 : UdpState := { s' with rows := rows1, deferred_at := core.num.U64.MAX }
      obtain ⟨r, hns, hfound⟩ := next_sender_raw mem hRows (s := s1) hcl.row_count
      have hbne : (now != s'.deferred_at) = true := by simp [hnow]
      have hsel : (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'; ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now; ok (u2, at1)) = ok (s1, r) := by
        simp only [hdef, ↓reduceIte]; unfold Udp.next_sender_maybe_deferred; simp [hbne, hcd, s1, hns]
      refine ⟨s1, r, hsel, ?_⟩
      rcases r with _ | at_
      · intro i sock hi hsi; exact Or.inl (hfound i sock hi hsi)
      · obtain ⟨hatLt, sock1, hrow1, hne⟩ := hfound
        have hOrig : ∃ sock', (uRowsCont mem).row s'.rows at_ = ok (some sock') ∧ sock1.tx = sock'.tx := by
          obtain ⟨o0, _, hA⟩ := hRows.law.agree s'.rows at_
          have hAfter := hcl.after at_ (Nat.zero_le _) hatLt
          cases o0 with
          | none => rw [hAfter.1 hA.row] at hrow1; cases Library.ok_inj hrow1
          | some sock' =>
            have hEq := Option.some.inj (Library.ok_inj ((hAfter.2 sock' hA.row).symm.trans hrow1))
            exact ⟨sock', hA.row, by rw [← hEq]⟩
        exact mkHead s1 at_ sock1 hErr rec.config rec.bootstrapMode hcl.row_count hatLt hrow1 hne hOrig hsel

/-- Sender selection with membership in the selected socket's retained queue. -/
theorem retainedCheckSourcesReceipt_select_head (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hErr : s'.send_error = none) (now : U64) :
    ∃ (s1 : UdpState) (r : Option Usize),
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, r) ∧
      match r with
      | none =>
          ∀ i sock, i.val < n.val → (uRowsCont mem).row s1.rows i = ok (some sock) →
            sock.tx.len = 0#usize ∨
              (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
      | some at_ =>
          ∃ sock m' rest met pay ps,
            RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
            ps ∈ pendingAtRow at_ tagged := by
  obtain ⟨s1, r, hSelect, hResult⟩ := retainedCheckSourcesReceipt_select_head_position mem hRows rec hErr now
  refine ⟨s1, r, hSelect, ?_⟩
  cases r with
  | none => exact hResult
  | some at_ =>
      obtain ⟨sock, m', rest, met, pay, ps, hHead, hFirst, _⟩ := hResult
      obtain ⟨tail, hQueue⟩ := List.head?_eq_some_iff.mp hFirst
      exact ⟨sock, m', rest, met, pay, ps, hHead, hQueue ▸ List.mem_cons_self⟩

end RetainedSourceHead

#print axioms awaits_source_false_of_nonzero
#print axioms held_source_false_of_unchecked
#print axioms same_family_of_bootSend
#print axioms drop_and_recheck_head
#print axioms retained_prepared_downstream_outcomes
#print axioms retainedCheckSourcesReceipt_select_head_position
#print axioms retainedCheckSourcesReceipt_select_head

end StackGlue.Poll
