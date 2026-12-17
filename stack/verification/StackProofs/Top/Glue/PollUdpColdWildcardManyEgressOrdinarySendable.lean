import StackProofs.Top.Glue.PollUdpRetainedBundlePrepare

/-! # The IP send of a prepared ordinary entry, read from its own row

`prepared_sendable_ipSend` takes a whole ordinary table. Here only the chosen
row's first entry is ordinary. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- `send_of` asks IP for the addresses it was given. -/
theorem send_of_addresses {src dst : addresses.Address} {e : Entry} {len : Usize} {init : Bool}
    {rq : Rd} (h : send_of src dst e len init = ok rq) : rq.source = src ∧ rq.destination = dst := by
  unfold send_of at h
  cases e with
  | Outbound =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h; exact ⟨rfl, rfl⟩
  | Datagram =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h; exact ⟨rfl, rfl⟩

section UdpPreparedSendable

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem resolved_of_nonzero (addr : addresses.Address) (s4 : U32) (s6 : U128)
    (nonzero : (toAddress addr).zero = false) : resolved addr s4 s6 = ok addr := by
  cases addr with
  | V4 bytes =>
    have h : core.num.U32.from_be_bytes bytes ≠ 0#u32 := by
      intro hz
      have hval : (core.num.U32.from_be_bytes bytes).val = 0 := by rw [hz]; rfl
      rw [CodecMeaning.u32_from_be_bytes, beNat_zero_iff] at hval
      have : (toAddress (.V4 bytes)).zero = true := by
        simpa [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets] using hval
      rw [this] at nonzero
      cases nonzero
    simp [resolved, lift, h]
  | V6 bytes =>
    have h : core.num.U128.from_be_bytes bytes ≠ 0#u128 := by
      intro hz
      have hval : (core.num.U128.from_be_bytes bytes).val = 0 := by rw [hz]; rfl
      rw [CodecMeaning.u128_from_be_bytes, beNat_zero_iff] at hval
      have : (toAddress (.V6 bytes)).zero = true := by
        simpa [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets] using hval
      rw [this] at nonzero
      cases nonzero
    simp [resolved, lift, h]

/-- `prepared_sendable_ipSend` from the parts of the table it reads: the
configuration and the bootstrap permission. The queues of other rows are free. -/
theorem udp_prepared_sendable {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s1 : UdpState} {q : Udp.Host.RunWithResolution} {n : Usize}
    {hd : fictionet_core.layer.Header Rd}
    {at' : Usize} {sock : Socket U P} {met : Slice Meta} {pay : Slice U8} {m : Meta} {rest : List Meta}
    {addrR : fictionet_core.addresses.Address} {initializing : Bool}
    {pay2 : List U8} {packet : Udp.Host.PendingSend}
    (config : SimConfig mem c s1.source4 s1.source6 s1.size4_max s1.size6_max s1.addresses s1.send_error
      s1.send_error_at)
    (bootstrapMode : s1.bootstrap.mode = c.boot) (boot : BootOk mem c s1.rows q.udp.host.bootstrap n)
    (hReady : RetainedReady mem s1 n hd)
    (hch : s1.chosen = at') (hsock : (uRowsOd mem).row s1.rows at' = ok (some sock))
    (hv : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay)
    (hfam : fits_family m.remote m.len s1.size4_max s1.size6_max = ok true)
    (hadd : HEADER + m.len = ok hd.len)
    (hrq : send_of addrR m.remote m.entry hd.len initializing = ok hd.requested)
    (hcase : (initializing = false ∧ (∀ b0, mem.BOOTSTRAP = ok b0 → (unspecOf m.entry && acquiringOf b0) = false) ∧
        resolved m.local s1.source4 s1.source6 = ok addrR) ∨
      (initializing = true ∧ addrR = m.local ∧ bootOf m.entry = true ∧
        mem.BOOTSTRAP = ok .Acquiring ∧ BootsNow (uRowsOd mem) s1.rows n m))
    (hSend : RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay2 m packet)
    (hBounds : m.offset.val + m.len.val ≤ pay2.length) :
    packet.taken.ended = false ∧
    ∃ (A : Udp.IpAddrs) (sp : U16),
      SendableOut c q.udp.host (committedReq packet.request packet.taken.source)
        (some (toAddress m.local)) addrR m hd.len hd.requested A sp := by
  have hLive : ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
      o.check ≠ .Withdrawn ∧ o.check ≠ .Revoked := by
    intro o hEnt
    rcases hcase with ⟨_, hNoU, hRes⟩ | ⟨_, _, hBootT, _, _⟩
    · have hNoUc := hNoU c.boot boot.mode
      have hSendable := hReady.sendable at' sock met pay m rest hch hsock hv (by rw [bootstrapMode]; exact hNoUc)
      obtain ⟨answer, hCall, hSpec⟩ := sendable_spec mem s1 m
      have hAnswer := Library.ok_inj (hCall.symm.trans hSendable)
      obtain ⟨hSO, _⟩ := hSpec.mp hAnswer
      obtain ⟨o2, hEnt2, _, _, _, _, hKind2⟩ := hSend.outbound
      have hChkEq : o.check = o2.check :=
        congrArg (fun entry => match entry with
          | .Outbound _ check _ _ _ => check
          | _ => SourceCheck.Unchecked) (hEnt.symm.trans hEnt2)
      rw [hChkEq]
      rcases hKind2 with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, hNz, hAbs, _⟩
      · exfalso; have : (unspecOf m.entry && acquiringOf c.boot) = true := by
          simp [hEnt2, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]
        rw [this] at hNoUc; cases hNoUc
      · exfalso; have : (unspecOf m.entry && acquiringOf c.boot) = true := by
          simp [hEnt2, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]
        rw [this] at hNoUc; cases hNoUc
      · rw [hH]; exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
      · exfalso
        rcases hSO with hHO | hSOk
        · simp [hEnt2, hW, checkedOf] at hHO
        · rw [config.source4, config.source6] at hSOk hRes
          obtain ⟨_, source⟩ := src_facts config.cfg_ok (Or.inl hSOk)
            (resolved_of_nonzero m.local c.s4 c.s6 hNz)
          exact hAbs source.host
    · rw [hEnt] at hBootT; cases hC : o.check <;> simp [hC, bootOf] at hBootT ⊢
  obtain ⟨hEndF, hSendComm⟩ := hSend.toSendOf_committed hLive
  have hCase' : ResolvedSend c m addrR initializing ∨
      InitSend c q.udp.host (committedReq packet.request packet.taken.source) m addrR initializing := by
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, h2 c.boot boot.mode, by rw [← config.source4, ← config.source6]; exact h3⟩
    · refine Or.inr ⟨h1, h2, unspecOf_of_bootOf_eq h3, ?_⟩
      obtain ⟨_, j, sj, hat⟩ := h5
      obtain ⟨o, ho⟩ := hSendComm.outbound
      have hcb : c.boot = .Acquiring := Result.ok_injective (boot.mode.symm.trans h4)
      simp only [sendFactsOf, List.any_eq_true, beq_iff_eq]
      refine ⟨portOfSock sj, (boot.ports _).2 ⟨j, sj,
        ⟨hat.below, hat.row, (by rw [hat.port_eq]; exact hat.port_ne), hat.acquiring, hcb⟩, rfl⟩, ?_⟩
      simp [portOfSock, hat.port_eq, ho.entry, portOfEntry, ho.src_port]
  exact ⟨hEndF, sendable_ipSend config.size4_max config.size6_max config.cfg_ok hfam hadd hrq
    hSendComm hBounds hCase'⟩

end UdpPreparedSendable

#print axioms udp_prepared_sendable

end StackGlue.Poll
