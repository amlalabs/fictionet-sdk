import LayerUdpAcceptance.Net
import UdpLayer.Top.Rfc.Send
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Effect.QueueFront

/-! # RFC acceptance of the UDP layer: binding port 53

The calls the `udp_meets_rfc` mutant run makes on `net`'s default layer:
binding port 53, `prepare` owing nothing, and an empty receive
(`LayerUdpAcceptance.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- An empty byte slice. -/
def emptySl : Slice U8 := sl []

/-- `Udp.call` binding port 53 on `initLayer` succeeds at handle `0` and leaves
`bound53Layer`. -/
theorem init_bind53 :
    Udp.call memOne initLayer 0#u64 (.Bind (UdpBuild.bindRequest 53#u16)) emptySl =
      ok (some (.Bound (.Bound (UdpBuild.receivePort 53#u16)) (some 0#usize)), bound53Layer, emptySl) := by
  have h01 : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : z = 1#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have hlt01 : (0#usize : Usize) < 1#usize := by decide
  have hnlt11 : ¬ ((1#usize : Usize) < 1#usize) := by decide
  have h53ne0 : (53#u16 : U16) ≠ 0#u16 := by decide
  have hsb : Socket.bind (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0 (UdpBuild.bindRequest 53#u16) =
      ok (.Bound (UdpBuild.receivePort 53#u16), sock53Bound) := by
    unfold Socket.bind
    simp only [sock0, sock53Bound, h53ne0, ↓reduceIte, UdpEffect.socket_receive_port_eq, bind_ok]
  have hck : Socket.check_source (refS Meta) (mutS Meta) (refS U8) (mutS U8) listAd sock53Bound 167772161#u32
      0#u128 noAddrs = ok sock53Top := by
    have hq : Queue.check_sources (refS Meta) (mutS Meta) (refS U8) (mutS U8) listAd netQueue8192 167772161#u32
        0#u128 noAddrs = ok netQueue8192 := by
      have hnlt : ¬ ((0#usize : Usize) < netQueue8192.len) := by
        rw [show netQueue8192.len = 0#usize from rfl]; decide
      unfold Queue.check_sources
      simp only [refS, bind_ok]
      rw [Queue.check_sources_loop]
      simp only [hnlt, ↓reduceIte, bind_ok]
    have h4 : check listAd 167772161#u32 0#u128 noAddrs (.V4 (Std.Array.repeat 4#usize 0#u8)) =
        ok SourceCheck.Held := by
      have hz : core.num.U32.from_be_bytes (Std.Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      have hg : UdpEffect.isGroup4 167772161#u32 = false := by
        have h := UdpEffect.group4_eq 167772161#u32
        rw [init_g4] at h; exact (Library.ok_inj h).symm
      rw [UdpEffect.check_eq noAddrs_reads]
      simp [UdpEffect.checkOf, UdpEffect.checkHeld, hz, hg]
    have h6 : check listAd 167772161#u32 0#u128 noAddrs (.V6 (Std.Array.repeat 16#usize 0#u8)) =
        ok SourceCheck.Unchecked := by
      have hz : core.num.U128.from_be_bytes (Std.Array.repeat 16#usize 0#u8) = 0#u128 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
      rw [UdpEffect.check_eq noAddrs_reads]
      simp [UdpEffect.checkOf, UdpEffect.checkHeld, hz]
    unfold Socket.check_source
    simp only [sock53Bound, h4, h6, hq, bind_ok]
    rfl
  have hloop1 : Udp.bind_loop0 memOne (some sock0) 167772161#u32 0#u128 noAddrs 53#u16 1#usize 0#usize
      1#usize = ok (.Bound (UdpBuild.receivePort 53#u16), some 0#usize, some sock53Top) := by
    rw [Udp.bind_loop0]
    simp only [hnlt11, ↓reduceIte]
    dsimp only [memOne]
    rw [show oneRow.row_mut (some sock0) 0#usize = ok (some sock0, fun o => o) from rfl]
    simp [hsb, hck]
  have hloop0 : Udp.bind_loop0 memOne (some sock0) 167772161#u32 0#u128 noAddrs 53#u16 1#usize
      core.num.Usize.MAX 0#usize =
      ok (.Bound (UdpBuild.receivePort 53#u16), some 0#usize, some sock53Top) := by
    rw [Udp.bind_loop0]
    simp only [hlt01, ↓reduceIte]
    have hr0 : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row (some sock0) 0#usize = ok (some sock0) := rfl
    have hp0 : sock0.port = 0#u16 := rfl
    rw [hr0]
    simp only [bind_ok, hp0, ↓reduceIte, h01, hloop1]
  have hbind : Udp.bind memOne initLayer (UdpBuild.bindRequest 53#u16) =
      ok (.Bound (.Bound (UdpBuild.receivePort 53#u16)) (some 0#usize), bound53Layer) := by
    unfold Udp.bind
    have hc0 : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.count initLayer.rows = ok 1#usize := rfl
    simp only [h53ne0, ↓reduceIte, hc0, bind_ok]
    rw [show initLayer.rows = some sock0 from rfl, show initLayer.source4 = 167772161#u32 from rfl,
      show initLayer.source6 = 0#u128 from rfl, show initLayer.addresses = noAddrs from rfl, hloop0]
    simp only [bind_ok]
    rfl
  unfold Udp.call
  dsimp only
  rw [hbind]
  simp only [bind_ok]
  rfl

/-- `bound53Layer` has empty send queues and no pending send error, so `prepare`
answers `none` (it owes no output). -/
theorem bound53_not_owes :
    ¬ ∃ hd s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memOne bound53Layer 0#u64 =
        ok (some hd, s') := by
  have hq : ∀ i s, i.val < (1#usize).val → oneRow.row bound53Layer.rows i = ok (some s) →
      txInv (refS Meta) (refS U8) s.tx := by
    intro i s hi hrow
    obtain ⟨-, hs⟩ := oneRow_some hi hrow
    simp only [bound53Layer, Option.some.injEq] at hs
    subst hs
    intro met pay hm hp
    simp only [refS, Result.ok.injEq] at hm hp
    subst hm hp
    exact ⟨by simp only [sock53Top, netQueue8192, Slice.length, Slice.from_val, List.length_replicate]; exact Nat.zero_le 8,
      fun h => absurd rfl h,
      fun k hk => by simp only [sock53Top, netQueue8192] at hk; exact absurd hk (Nat.not_lt_zero k)⟩
  obtain ⟨o, self1, hprep, hrows1, hm⟩ :=
    send_rfc memOne .Off bound53Layer rfl 0#u64 1#usize
      (lawfulS Meta) (lawfulS U8) oneRow_law rfl rfl rfl hq (by
        obtain ⟨v4, v6, hv4, hv6, h4, h6⟩ := noAddrs_ok bound53Layer.source4
        refine ⟨v4, v6, hv4, hv6, h4, h6, fun i s met m hi hrow hne _ _ => absurd ?_ hne⟩
        obtain ⟨-, hs⟩ := oneRow_some hi hrow
        simp only [bound53Layer, Option.some.injEq] at hs
        subst hs; rfl)
  rintro ⟨hd, s', hp⟩
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memOne bound53Layer 0#u64 = _ at hprep
  rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨-, i, s, -, -, -, -, -, -, -, -, hi, hrow, hne, -⟩ := hm
  rw [hrows1] at hrow
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [bound53Layer, Option.some.injEq] at hs
  subst hs
  exact hne rfl

/-- `bound53Layer` holds nothing the layer below deferred: clearing it
(`unblocked`) leaves the layer as it is, and it still owes no output. -/
theorem bound53_not_heldBack :
    ¬ ∃ s₁, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked memOne
        bound53Layer = ok s₁ ∧ ∃ hd s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memOne s₁ 0#u64 =
        ok (some hd, s') := by
  rintro ⟨s₁, hu, hd, s', hp⟩
  have hsame : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked memOne
      bound53Layer = ok bound53Layer := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    simp [bound53Layer, UdpBuild.udp]
  rw [hsame, Result.ok.injEq] at hu
  subst hu
  exact bound53_not_owes ⟨hd, s', hp⟩

/-- `Receive 0` on `bound53Layer` returns `Received 0 none` because its receive
queue is empty. -/
theorem bound53_recv_none :
    Udp.call memOne bound53Layer 0#u64 (.Receive 0#usize) emptySl =
      ok (some (.Received 0#usize none), bound53Layer, emptySl) := by
  have hlen0 : sock53Top.rx.len = 0#usize := rfl
  have hrec : Socket.receive (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Top 0#usize emptySl =
      ok (some (.Received 0#usize none), sock53Top, emptySl) := by
    unfold Socket.receive
    rw [(UdpQueue.front_effect (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Top.rx none).mpr
      (.empty hlen0)]
    simp only [bind_ok]
  unfold Udp.call
  dsimp only
  have hrm : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut bound53Layer.rows 0#usize =
      ok (some sock53Top, fun o => o) := rfl
  rw [hrm]
  simp only [bind_ok]
  change (Socket.receive (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Top 0#usize emptySl >>=
    fun (o1, s1, out1) => ok (o1, { bound53Layer with rows := some s1 }, out1)) = _
  rw [hrec]
  simp only [Bind.bind, bind_ok]
  rfl

end UdpLayerAcceptance
