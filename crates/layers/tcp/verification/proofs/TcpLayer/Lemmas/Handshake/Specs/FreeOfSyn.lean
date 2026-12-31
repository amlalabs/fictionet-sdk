import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Inv.FreeToAnswer
import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.DecodedWords

/-! # No row owes a reset for the pair of a SYN that may be answered -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}

private theorem syn_flags (flags : BitVec 8) (alone : flags &&& 23#8 = 2#8) : flags &&& 22#8 = 2#8 := by
  revert flags; decide

/-- The sockets are those of the decoded segment. -/
theorem FreeToAnswer.none_owed {proto : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    (free : FreeToAnswer mem s (.Upward (.Transport proto d)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (flags : sg.flags = decoded.fields.flags) (syn : TcpEffect.Cookie.synOnly sg = arrive.SYN)
    (named : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends) :
    ∀ i row, SlotSome mem s i row → TcpEffect.resetEnds row.reset ≠ some ends := by
  obtain ⟨_, _, addresses', network', -⟩ := TcpEffect.typed_network d
  cases Library.ok_inj (addresses.symm.trans addresses')
  cases Library.ok_inj (network.symm.trans network')
  have alone := syn_flags decoded.fields.flags.bv (by
    have := congrArg UScalar.bv syn
    simpa [TcpEffect.Cookie.synOnly, flags, arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq, arrive.FIN_eq] using this)
  have asked := TcpLayerTopHandshakeSpecs.asks_of_flags decode (by
    simp only [arrive.SYN_eq, arrive.RST_eq, arrive.ACK_eq]
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat alone))
  exact free.gone ends ⟨bytes, _, _, data, asked, (TcpLayerTopHandshakeSpecs.decoded_words decode).2.1, named⟩

/-- No reset of an ABORT is owed for the sockets of a SYN that may be answered. -/
theorem FreeToAnswer.syn_apart {laws : TcpStorageLaws mem} {log : List (HostCalls.CallsEv Msg)} {proto : U8}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {wire : Segment}
    (free : FreeToAnswer mem s (.Upward (.Transport proto d))) (queue : HostOwedMatch mem laws s log)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (flags : wire.header.flags = Flags.ofNat decoded.fields.flags.val) (rst : wire.header.flags.rst = false)
    (ack : wire.header.flags.ack = false) (syn : wire.header.flags.syn = true) :
    NoneOwed log ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
  obtain ⟨_, _, addresses', network', -⟩ := TcpEffect.typed_network d
  cases Library.ok_inj (addresses.symm.trans addresses')
  cases Library.ok_inj (network.symm.trans network')
  obtain ⟨ends, named, localPort, remotePort, across⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec _ decoded.fields.source_port decoded.fields.destination_port
  rw [flags] at rst ack syn
  have asks := TcpLayerTopHandshakeSpecs.asks_of_decoded decode
    ⟨syn ▸ TcpLayerArrive.has_syn _, rst ▸ TcpLayerArrive.has_rst _, ack ▸ TcpLayerArrive.has_ack _⟩
  have gone := free.gone ends ⟨bytes, _, _, data, asks, (TcpLayerTopHandshakeSpecs.decoded_words decode).2.1, named⟩
  obtain ⟨_, _, _⟩ := ends
  subst localPort remotePort across
  cases src <;> cases dst <;> simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq, reduceCtorEq] at network <;>
    rw [← network] at gone <;> exact fun {_} => TcpLayerTopHandshakeOpen.none_owed queue gone

end TcpLayerTopInv
