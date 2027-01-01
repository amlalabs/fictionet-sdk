import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_prepare
import UdpLayer.Effect.Protocol
import UdpLayer.Effect.Pull
import UdpLayer.Effect.SendOf

/-! # Effect of UDP's `prepare`

It holds back while a refusal waits for `pull`. Else it looks at the datagram the socket whose turn
it is sends next (`NextTurn`), and offers it when it can go now (`ready`). The only proof that
unfolds `prepare`.

Every header it returns asks IP for no receiver limit, for UDP's protocol number (`prepare_fixed`) and for as many
octets as it names (`prepare_payload`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `prepare` returns: the header of a datagram for the layer below, or none. -/
abbrev Prepared := Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))

/-- The runs of `prepare`. -/
inductive Prepares (s : Udp X M P R AD) (now : U64) : Prepared → Udp X M P R AD → Prop
  /-- A refusal waits for `pull`. -/
  | owed (owes : s.send_error ≠ none) : Prepares s now none { s with chosen := core.num.Usize.MAX }
  /-- No socket has its turn. -/
  | idle {s1 : Udp X M P R AD} (free : s.send_error = none) (turn : NextTurn mem s now none s1) :
      Prepares s now none { s1 with chosen := core.num.Usize.MAX }
  /-- The socket has no datagram queued. -/
  | empty {at_ : Usize} {s1 : Udp X M P R AD} (free : s.send_error = none) (turn : NextTurn mem s now (some at_) s1)
      (first : Udp.first mem s1 at_ = ok none) : Prepares s now none { s1 with chosen := core.num.Usize.MAX }
  /-- The socket's next datagram cannot go: `pull` judges it. -/
  | unfit {at_ : Usize} {m : Meta} {s1 : Udp X M P R AD} (free : s.send_error = none)
      (turn : NextTurn mem s now (some at_) s1) (first : Udp.first mem s1 at_ = ok (some m))
      (cannot : CanGo mem s1 m false) : Prepares s now none { s1 with chosen := core.num.Usize.MAX }
  /-- It can go, from its own source, or from the unspecified address while the host acquires one. -/
  | ready {at_ len : Usize} {m : Meta} {s1 : Udp X M P R AD} {initializing : Bool}
      {source : fictionet_core.addresses.Address} {requested : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
      (free : s.send_error = none) (turn : NextTurn mem s now (some at_) s1)
      (first : Udp.first mem s1 at_ = ok (some m)) (can : CanGo mem s1 m true)
      (unspecified : unspecified_source mem m s1.bootstrap = ok initializing)
      (from_ : (if initializing then ok m.local else resolved m.local s1.source4 s1.source6) = ok source)
      (total : HEADER + m.len = ok len) (asked : send_of source m.remote m.entry len initializing = ok requested) :
      Prepares s now (some { len, requested, least := 0#usize }) { s1 with chosen := at_ }

/-- `prepare`'s answer is one of its runs. -/
theorem prepares_of_prepare {s s' : Udp X M P R AD} {now : U64} {o : Prepared}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (o, s')) :
    Prepares mem s now o s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare at run
  cases owes : s.send_error with
  | some why =>
    simp only [owes] at run
    rw [← owes] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .owed fun free => nomatch owes.symm.trans free
  | none =>
    simp only [owes] at run
    obtain ⟨s1, retried, run⟩ := Library.bind_ok_inv run
    obtain ⟨turn, found, run⟩ := Library.bind_ok_inv run
    have next : NextTurn mem s now turn s1 := ⟨retried, found⟩
    cases turn with
    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .idle owes next
    | some at_ =>
      obtain ⟨head, first, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .empty owes next first
      | some m =>
        obtain ⟨b, source, run⟩ := Library.bind_ok_inv run
        cases b with
        | true =>
          simp only [↓reduceIte, Udp.prepare_unspecified] at run
          obtain ⟨can, asked, run⟩ := Library.bind_ok_inv run
          cases can with
          | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .unfit owes next first (.acquiring source asked)
          | true =>
            obtain ⟨_, total, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, request, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact .ready owes next first (.acquiring source asked) source rfl total request
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨can, asked, run⟩ := Library.bind_ok_inv run
          cases can with
          | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .unfit owes next first (.sourced source asked)
          | true =>
            obtain ⟨_, from_, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, total, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, request, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact .ready owes next first (.sourced source asked) source from_ total request

/-- A run gives `prepare`'s answer. -/
theorem prepare_of_prepares {s s' : Udp X M P R AD} {now : U64} {o : Prepared} (run : Prepares mem s now o s') :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (o, s') := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
  cases run with
  | owed owes =>
    obtain ⟨why, is⟩ := Option.ne_none_iff_exists'.1 owes
    simp only [is]
  | idle free turn => simp only [free, turn.retried, turn.next, Std.bind_ok]
  | empty free turn first => simp only [free, turn.retried, turn.next, first, Std.bind_ok]
  | unfit free turn first cannot =>
    cases cannot with
    | acquiring source asked =>
      simp only [free, turn.retried, turn.next, first, source, Udp.prepare_unspecified, asked, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte]
    | sourced source asked =>
      simp only [free, turn.retried, turn.next, first, source, asked, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  | ready free turn first can unspecified from_ total request =>
    cases can with
    | acquiring source asked =>
      obtain rfl := Library.ok_inj (source.symm.trans unspecified)
      obtain rfl := Library.ok_inj from_
      simp only [free, turn.retried, turn.next, first, source, Udp.prepare_unspecified, asked, total, request,
        Std.bind_ok, ↓reduceIte]
    | sourced source asked =>
      obtain rfl := Library.ok_inj (source.symm.trans unspecified)
      simp only [Bool.false_eq_true, ↓reduceIte] at from_
      simp only [free, turn.retried, turn.next, first, source, asked, from_, total, request, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte]

end UdpLayerSim

namespace UdpEffect

/-- Every header `prepare` gives down asks IP for no receiver limit and UDP's protocol 17. -/
theorem prepare_fixed {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  cases UdpLayerSim.prepares_of_prepare mem prepared with
  | ready _ _ _ _ _ _ _ asked =>
    obtain ⟨no_limit, protocol⟩ := send_of_fixed asked
    exact ⟨no_limit, protocol.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

/-- Every header `prepare` gives down asks IP for the octets it names, up to the largest `u32`. -/
theorem prepare_payload {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.payload.val = min hd.len.val 4294967295 := by
  cases UdpLayerSim.prepares_of_prepare mem prepared with
  | ready _ _ _ _ _ _ _ asked => exact send_of_payload asked

end UdpEffect
