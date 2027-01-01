import UdpLayer.Effect.Bind
import UdpLayer.Effect.Unblocked
import UdpLayer.Effect.SocketBind
import LayerUdpAcceptance.Net
import UdpLayer.Top.Rfc.Send
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Effect.QueueFront
import UdpLayer.Effect.SocketReceive
import UdpLayer.Effect.Call

/-! # RFC acceptance of the UDP layer: binding port 53

The calls the `udp_meets_rfc` mutant run makes on `net`'s default layer:
binding port 53, `prepare` owing nothing, and an empty receive
(`LayerUdpAcceptance.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- An empty byte slice. -/
def emptySl : Slice U8 := sl []

theorem unbound0 : Socket.unbound (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0 = ok true := by
  have places : netQueue8192.meta.len ≠ 0#usize := by
    intro none_
    have long := congrArg UScalar.val none_
    simp only [slice_len_val, netQueue8192, Slice.length, Slice.from_val, List.length_replicate] at long
    cases long
  unfold Socket.unbound Queue.sizes memory.QueueSizes.none
  rw [ite_eq_left (show sock0.port = 0#u16 from rfl), show (refS Meta).as_ref sock0.rx.meta = ok netQueue8192.meta from rfl,
    show (refS U8).as_ref sock0.rx.payload = ok netQueue8192.payload from rfl]
  simp [places]

/-- `Udp.call` binding port 53 on `initLayer` succeeds at handle `0` and leaves
`bound53Layer`. -/
theorem init_bind53 :
    Udp.call memOne initLayer 0#u64 (.Bind (UdpBuild.bindRequest 53#u16)) emptySl =
      ok (some (.Bound (.Bound (UdpBuild.receivePort 53#u16)) (some 0#usize)), bound53Layer, emptySl) := by
  have some_ : (53#u16 : U16) ≠ 0#u16 := by decide
  have checked : ∀ s1, Socket.bind (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0 (UdpBuild.bindRequest 53#u16) =
      ok (.Bound (UdpBuild.receivePort 53#u16), s1) →
      UdpLayerSim.bindCheck memOne initLayer s1 = ok sock53Top := by
    intro s1 bound
    rw [UdpLayerSim.socket_bind_bound _ _ _ _ sock0 (UdpBuild.bindRequest 53#u16) some_] at bound
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj bound)
    have h4 : UdpEffect.checkOf 167772161#u32 0#u128 noAddrs (.V4 (Std.Array.repeat 4#usize 0#u8)) =
        SourceCheck.Held := by
      have hz : core.num.U32.from_be_bytes (Std.Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      have hg : UdpEffect.isGroup4 167772161#u32 = false := by
        have h := UdpEffect.group4_eq 167772161#u32
        rw [init_g4] at h; exact (Library.ok_inj h).symm
      simp [UdpEffect.checkOf, UdpEffect.checkHeld, hz, hg]
    have h6 : UdpEffect.checkOf 167772161#u32 0#u128 noAddrs (.V6 (Std.Array.repeat 16#usize 0#u8)) =
        SourceCheck.Unchecked := by
      have hz : core.num.U128.from_be_bytes (Std.Array.repeat 16#usize 0#u8) = 0#u128 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
      simp [UdpEffect.checkOf, UdpEffect.checkHeld, hz]
    refine (UdpQueue.check_source_empty (refS Meta) (mutS Meta) (refS U8) (mutS U8) listAd sock53Bound rfl rfl
      167772161#u32 0#u128 noAddrs_reads).trans ?_
    change ok { sock53Bound with
      checked4 := UdpEffect.checkOf 167772161#u32 0#u128 noAddrs (.V4 (Std.Array.repeat 4#usize 0#u8))
      checked6 := UdpEffect.checkOf 167772161#u32 0#u128 noAddrs (.V6 (Std.Array.repeat 16#usize 0#u8)) } = _
    rw [h4, h6]
    rfl
  have hbind : Udp.bind memOne initLayer (UdpBuild.bindRequest 53#u16) =
      ok (.Bound (.Bound (UdpBuild.receivePort 53#u16)) (some 0#usize), bound53Layer) := by
    have row0 : ∀ {j : Usize}, j.val < (1#usize : Usize).val → j = 0#usize := fun inside =>
      UScalar.eq_of_val_eq (Nat.lt_one_iff.1 inside)
    have run := UdpLayerSim.bind_spec memOne oneRow_ok initLayer (UdpBuild.bindRequest 53#u16) (n := 1#usize) rfl
      (fun {i s} row => ⟨true, by
        by_cases first : i = 0#usize <;> simp [memOne, initLayer, oneRow, first] at row
        exact row ▸ unbound0⟩) nofun (fun F s0 inside row _ o s1 bound => by
        obtain rfl := row0 inside
        obtain rfl := Option.some.inj (Library.ok_inj row)
        have wrote := bound
        rw [UdpLayerSim.socket_bind_bound _ _ _ _ sock0 (UdpBuild.bindRequest 53#u16) some_] at wrote
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj wrote)
        exact ⟨_, checked s1 bound⟩)
    generalize called : Udp.bind memOne initLayer (UdpBuild.bindRequest 53#u16) = answer at run
    cases run with
    | port_zero _ remote => cases remote
    | not_local _ address => cases address
    | mismatch _ _ _ address => cases address
    | ephemeral _ zero => exact absurd zero some_
    | explicit _ _ scan =>
      cases scan with
      | clash j out =>
        obtain ⟨sock, row, port, _⟩ := out.clash
        obtain rfl := row0 out.below
        obtain rfl := Option.some.inj (Library.ok_inj row)
        exact absurd rfl port
      | full _ none_ _ => exact absurd ⟨sock0, rfl, unbound0⟩ (none_ 0#usize (by decide))
      | binds _ F w out =>
        obtain rfl := row0 out.below
        have row := out.row
        have bound := out.bind
        have check := out.check
        have result := out.result
        obtain ⟨old, back, new, w1, w2⟩ := w
        obtain ⟨taken, rfl⟩ := Prod.mk.inj (Library.ok_inj row)
        obtain rfl := Option.some.inj taken
        have wrote := bound
        rw [UdpLayerSim.socket_bind_bound _ _ _ _ sock0 (UdpBuild.bindRequest 53#u16) some_] at wrote
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj wrote)
        obtain rfl := Library.ok_inj ((checked _ bound).symm.trans check)
        cases result
        rfl
  exact UdpEffect.call_bind 0#u64 emptySl hbind

/-- `bound53Layer` has empty send queues and no pending send error, so `prepare`
answers `none` (it owes no output). -/
theorem bound53_not_owes :
    ¬ ∃ hd s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare memOne bound53Layer 0#u64 =
        ok (some hd, s') := by
  have hq : ∀ i s, i.val < (1#usize).val → oneRow.row bound53Layer.rows i = ok (some s) →
      s.waiting = 0#usize ∧ txInv (refS Meta) (refS U8) s.tx := by
    intro i s hi hrow
    obtain ⟨-, hs⟩ := oneRow_some hi hrow
    simp only [bound53Layer, Option.some.injEq] at hs
    subst hs
    refine ⟨rfl, fun met pay hm hp => ?_⟩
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
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare memOne bound53Layer 0#u64 = _ at hprep
  rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨-, i, s, -, -, -, -, -, -, -, -, -, hi, hrow, hne, -⟩ := hm
  rw [hrows1] at hrow
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [bound53Layer, Option.some.injEq] at hs
  subst hs
  exact hne rfl

/-- `bound53Layer` holds nothing the layer below deferred: clearing it
(`unblocked`) leaves the layer as it is, and it still owes no output. -/
theorem bound53_not_heldBack :
    ¬ ∃ s₁, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked memOne
        bound53Layer = ok s₁ ∧ ∃ hd s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare memOne s₁ 0#u64 =
        ok (some hd, s') := by
  rintro ⟨s₁, hu, hd, s', hp⟩
  have hsame : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked memOne
      bound53Layer = ok bound53Layer :=
    UdpEffect.unblocked_quiet memOne rfl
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
    exact UdpLayerSim.receive_empty _ _ _ _ ((UdpQueue.front_effect (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock53Top.rx none).mpr
      (.empty hlen0))
  have hrm : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut bound53Layer.rows 0#usize =
      ok (some sock53Top, fun o => o) := rfl
  exact UdpEffect.call_receive_some 0#u64 hrm hrec

end UdpLayerAcceptance
