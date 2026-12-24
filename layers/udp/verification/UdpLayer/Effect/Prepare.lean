import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import UdpLayer.Effect.Protocol
import UdpLayer.Effect.Pull
import UdpLayer.Effect.SendOf

/-! # Effect of `prepare` on the fixed header fields, and when it gives nothing

Every header `prepare` returns comes from `send_of`, so it asks IP for no receiver limit and UDP's
protocol number. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

private theorem prepare_unspecified_fixed {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (at_ : Usize) (m : Meta)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (prepared : Udp.prepare_unspecified mem s at_ m = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  unfold Udp.prepare_unspecified at prepared
  obtain ⟨b, -, prepared⟩ := Library.bind_ok_inv prepared
  cases b with
  | false => simp at prepared
  | true =>
    simp only [↓reduceIte] at prepared
    obtain ⟨i, -, prepared⟩ := Library.bind_ok_inv prepared
    obtain ⟨is, run, prepared⟩ := Library.bind_ok_inv prepared
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at prepared
    obtain ⟨rfl, -⟩ := prepared
    have ⟨noLimit, proto⟩ := send_of_fixed run
    exact ⟨noLimit, proto.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

/-- Every header `Layer.prepare` gives down asks IP for no receiver limit and UDP's protocol 17. -/
theorem prepare_fixed {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at prepared
  cases hse : s.send_error with
  | some _ => simp [hse] at prepared
  | none =>
    simp only [hse] at prepared
    obtain ⟨⟨s1, at_⟩, -, prepared⟩ := Library.bind_ok_inv prepared
    cases at_ with
    | none => simp at prepared
    | some at1 =>
      obtain ⟨o, -, prepared⟩ := Library.bind_ok_inv prepared
      cases o with
      | none => simp at prepared
      | some m =>
        obtain ⟨b, -, prepared⟩ := Library.bind_ok_inv prepared
        cases b with
        | true =>
          simp only [↓reduceIte] at prepared
          exact prepare_unspecified_fixed mem s1 s' at1 m hd prepared
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at prepared
          obtain ⟨b1, -, prepared⟩ := Library.bind_ok_inv prepared
          cases b1 with
          | false => simp at prepared
          | true =>
            simp only [↓reduceIte] at prepared
            obtain ⟨loc, -, prepared⟩ := Library.bind_ok_inv prepared
            obtain ⟨i, -, prepared⟩ := Library.bind_ok_inv prepared
            obtain ⟨is, run, prepared⟩ := Library.bind_ok_inv prepared
            simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at prepared
            obtain ⟨rfl, -⟩ := prepared
            have ⟨noLimit, proto⟩ := send_of_fixed run
            exact ⟨noLimit, proto.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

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
