import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import UdpLayer.Effect.Protocol
import UdpLayer.Effect.Pull
import UdpLayer.Effect.SendOf

/-! # Effect of `prepare` on the fields of the header, and when it gives nothing

Every header `prepare` returns comes from `send_of`, so it asks IP for no receiver limit, for UDP's
protocol number, and for as many octets as it names. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {now : U64}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

open UdpLayerSim in
/-- A header `prepare` gives down is asked for the first datagram of the socket whose turn it is: from the source it
names while the host acquires its address, else from the one that resolves to. Only the choice of the sender is
written. -/
theorem prepare_some (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s')) :
    ∃ at_ s1 m source initializing, s.send_error = none ∧ NextTurn mem s now (some at_) s1 ∧ s' = { s1 with chosen := at_ } ∧
      Udp.first mem s1 at_ = ok (some m) ∧ (if initializing then source = m.local else resolved m.local s1.source4 s1.source6 = ok source) ∧
      send_of source m.remote m.entry hd.len initializing = ok hd.requested := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at prepared
  cases failed : s.send_error <;> simp only [failed] at prepared
  swap
  · cases (Library.ok_pair_inj prepared).1
  obtain ⟨⟨s1, row⟩, select, prepared⟩ := Library.bind_ok_inv prepared
  cases row with
  | none => cases (Library.ok_pair_inj prepared).1
  | some at_ =>
    obtain ⟨entry, first, prepared⟩ := Library.bind_ok_inv prepared
    cases entry with
    | none => cases (Library.ok_pair_inj prepared).1
    | some m =>
      obtain ⟨unspecified, _, prepared⟩ := Library.bind_ok_inv prepared
      cases unspecified <;> simp only [Bool.false_eq_true, ↓reduceIte, Udp.prepare_unspecified] at prepared <;>
        obtain ⟨sendable, _, prepared⟩ := Library.bind_ok_inv prepared <;>
        cases sendable <;> simp only [Bool.false_eq_true, ↓reduceIte] at prepared <;>
        try cases (Library.ok_pair_inj prepared).1
      · obtain ⟨source, resolves, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨_, asked, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨header, rfl⟩ := Library.ok_pair_inj prepared
        cases Option.some.inj header
        exact ⟨at_, s1, m, source, false, rfl, nextTurn_of_select mem select, rfl, first, resolves, asked⟩
      · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨_, asked, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨header, rfl⟩ := Library.ok_pair_inj prepared
        cases Option.some.inj header
        exact ⟨at_, s1, m, m.local, true, rfl, nextTurn_of_select mem select, rfl, first, rfl, asked⟩

/-- Every header `Layer.prepare` gives down asks IP for no receiver limit and UDP's protocol 17. -/
theorem prepare_fixed (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, asked⟩ := prepare_some prepared
  have ⟨noLimit, proto⟩ := send_of_fixed asked
  exact ⟨noLimit, proto.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

/-- Every header `Layer.prepare` gives down asks IP for the octets it names, up to the largest `u32`. -/
theorem prepare_payload
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.payload.val = min hd.len.val 4294967295 :=
  have ⟨_, _, _, _, _, _, _, _, _, _, asked⟩ := prepare_some prepared
  send_of_payload asked

open UdpLayerSim in
/-- With no refusal owed, `prepare` gives nothing only when the socket whose turn it is has no
datagram that can go as it stands, or no socket has its turn. Only the choice of the sender is written. -/
theorem prepare_none {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {now : U64}
    (free : s.send_error = none)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (none, s')) :
    ∃ turn s1, NextTurn mem s now turn s1 ∧ s' = { s1 with chosen := core.num.Usize.MAX } ∧
      ∀ at_, turn = some at_ → Udp.first mem s1 at_ = ok none ∨
        ∃ m, Udp.first mem s1 at_ = ok (some m) ∧ CanGo mem s1 m false := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [free] at run
  obtain ⟨⟨s1, turn⟩, select, run⟩ := Library.bind_ok_inv run
  have next := nextTurn_of_select mem select
  cases turn with
  | none => exact ⟨none, s1, next, (Library.ok_pair_inj run).2.symm, nofun⟩
  | some at1 =>
    obtain ⟨head, first, run⟩ := Library.bind_ok_inv run
    refine ⟨some at1, s1, next, ?_⟩
    cases head with
    | none =>
      refine ⟨(Library.ok_pair_inj run).2.symm, ?_⟩
      rintro _ ⟨⟩
      exact .inl first
    | some m =>
      obtain ⟨b, source, run⟩ := Library.bind_ok_inv run
      suffices left : s' = { s1 with chosen := core.num.Usize.MAX } ∧ CanGo mem s1 m false by
        refine ⟨left.1, ?_⟩
        rintro _ ⟨⟩
        exact .inr ⟨m, first, left.2⟩
      cases b with
      | true =>
        simp only [↓reduceIte] at run
        unfold Udp.prepare_unspecified at run
        obtain ⟨can, sendable, run⟩ := Library.bind_ok_inv run
        cases can with
        | false => exact ⟨(Library.ok_pair_inj run).2.symm, .acquiring source sendable⟩
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨can, sendable, run⟩ := Library.bind_ok_inv run
        cases can with
        | false => exact ⟨(Library.ok_pair_inj run).2.symm, .sourced source sendable⟩
        | true =>
          simp only [↓reduceIte] at run
          iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1

end UdpEffect
