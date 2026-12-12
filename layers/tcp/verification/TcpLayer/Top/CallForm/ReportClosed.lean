import RfcFormTcpCalls
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import DatagramsInterface.Effect.ErroredBytes
import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.ErroredOriginalHeader
import DatagramsInterface.Effect.ErroredQuoted
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Lemmas.Flow.FindFor
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.Connection

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

set_option quotPrecheck false in
scoped notation:max "tcpReadingN" =>
  ({ below := fun _ b =>
       match b with
       | .never f => TcpProtoSpec.HostCalls.CallsBelow.sendError (ipRefusalN f)
       | .record (.Upward (.Transport _ dg)) =>
           let p : List U8 := (fictionet_interface_datagrams.Datagram.packet dg).val
           let v6 : Bool := decide ((p.headD 0#u8).val / 16 = 6)
           let src : AddressesRoutes.Address :=
             if v6 then
               AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
                 (if 24 ≤ p.length then ((p.drop 8).take 16).map UScalar.bv
                  else List.replicate 16 0#8)).toNat)
             else
               AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
                 (if 16 ≤ p.length then ((p.drop 12).take 4).map UScalar.bv
                  else List.replicate 4 0#8)).toNat)
           let dst : AddressesRoutes.Address :=
             if v6 then
               AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
                 (if 40 ≤ p.length then ((p.drop 24).take 16).map UScalar.bv
                  else List.replicate 16 0#8)).toNat)
             else
               AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
                 (if 20 ≤ p.length then ((p.drop 16).take 4).map UScalar.bv
                  else List.replicate 4 0#8)).toNat)
           let bs : TcpProtoSpec.Bytes :=
             if (fictionet_interface_datagrams.Datagram.start dg).val ≤
                  (fictionet_interface_datagrams.Datagram.end dg).val ∧
                (fictionet_interface_datagrams.Datagram.end dg).val ≤ p.length then
               octsN (p.slice
                 (fictionet_interface_datagrams.Datagram.start dg).val
                 (fictionet_interface_datagrams.Datagram.end dg).val)
             else []
           let net : TcpProtoSpec.Network :=
             match src, dst with
             | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
             | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
             | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32
           let bcast : Bool :=
             fictionet_interface_datagrams.Datagram.directed_broadcast dg ||
             (match fictionet_interface_datagrams.Datagram.link dg with
              | .Unicast => false
              | _ => true) ||
             TcpProtoSpec.Network.localGroup net
           let srcValid : Bool :=
             !fictionet_interface_datagrams.Datagram.source_directed_broadcast dg &&
             !fictionet_interface_datagrams.Datagram.source_anycast dg &&
             !TcpProtoSpec.Network.remoteGroup net
           let ce : Bool :=
             if p.length < 2 then false
             else if (p.getD 0 0#u8).val / 16 = 6 then
               ((((p.getD 0 0#u8).val % 16 * 16 +
                 (p.getD 1 0#u8).val / 16) % 4) == 3)
             else
               (((p.getD 1 0#u8).val % 4) == 3)
           TcpProtoSpec.HostCalls.CallsBelow.host
             (TcpProtoSpec.HostForm.Below.segment src dst
               { bytes := bs
                 facts :=
                   { segment := ()
                     broadcastDestination := bcast
                     sourceValid := srcValid
                     sourceUnspecified := TcpProtoSpec.unspecifiedSource src
                     more := false
                     ce := ce
                     returnRoute := none }
                 ip := { localAddress := dst, ipOptions := [] } })
       | .record (.Upward (.Error _ e)) =>
           TcpProtoSpec.HostCalls.CallsBelow.icmp (erroredN e)
       | .record (.ProbeDue _ pn) =>
           TcpProtoSpec.HostCalls.CallsBelow.pathNotice
             (toAddrN (fictionet_interface_datagrams.PathNotice.source pn))
             (toAddrN (fictionet_interface_datagrams.PathNotice.destination pn))
             (fictionet_interface_datagrams.PathNotice.tos pn).val
             (fictionet_interface_datagrams.PathNotice.mtu pn).val
     above := fun _ w =>
       match w with
       | .unit rq _ => nomatch rq
       | .request rq => nomatch rq
       | .call q => q.elim
       | .refusal _ => TcpProtoSpec.HostForm.Above.call 0 TcpProtoSpec.UserAsk.abort
     up := fun _ _ => False
     down := fun d o =>
       match d, o with
       | .unit rq octets, .reply src dst bs =>
           toAddrN (fictionet_interface_datagrams.IpSend.source rq) = src ∧
           toAddrN (fictionet_interface_datagrams.IpSend.destination rq) = dst ∧
           fictionet_interface_datagrams.IpSend.protocol rq = 6#u8 ∧
           (fictionet_interface_datagrams.IpSend.payload rq).val = octets.length ∧
           octsN octets = bs
       | .request rq, .reply src dst bs =>
           toAddrN (fictionet_interface_datagrams.IpSend.source rq) = src ∧
           toAddrN (fictionet_interface_datagrams.IpSend.destination rq) = dst ∧
           fictionet_interface_datagrams.IpSend.protocol rq = 6#u8 ∧
           (fictionet_interface_datagrams.IpSend.payload rq).val = bs.length
       | _, _ => False } :
    Reading
      (TcpProtoSpec.HostCalls.CallsBelow fictionet_interface_datagrams.IcmpMessage)
      TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above
      TcpProtoSpec.HostForm.Down
      (Took
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told
        (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport
          fictionet_interface_streams.tcp.TcpError)
        Empty
        fictionet_interface_datagrams.SendRefusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Empty)
      (Item
        (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))))

variable {M Bf Rn Rw Ow : Type}

theorem report_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Tcp.report mem s e = ok { s with too_big := none } := by
  simp only [TcpEffect.Tcp.report_eq]
  by_cases hproto : e.protocol != 6#u8
  · simp only [hproto, ↓reduceIte]
  · simp only [hproto, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bs, hbs'⟩ : ∃ bs, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok bs :=
      ⟨_, DatagramsEffect.errored_bytes_eq e⟩
    rw [hbs', bind_ok]
    by_cases hshort2 : Slice.len bs < 2#usize
    · simp only [hshort2, ↓reduceIte]
    · simp only [hshort2, ↓reduceIte]
      obtain ⟨quoted, hq'⟩ : ∃ quoted, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok quoted :=
        ⟨_, DatagramsEffect.errored_quoted_eq e⟩
      rw [hq', bind_ok]
      by_cases hshort : Slice.len quoted < 8#usize
      · simp only [hshort, ↓reduceIte]
      · simp only [hshort, ↓reduceIte]
        have hge8 : 8 ≤ quoted.length := by
          have : ¬ (Slice.len quoted).val < 8 := hshort
          rw [Slice.len_val] at this; omega
        obtain ⟨orig, horig'⟩ : ∃ orig, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok orig :=
          ⟨_, DatagramsEffect.errored_original_header_eq e⟩
        rw [horig', bind_ok]
        obtain ⟨oq, hoq, hoq_net⟩ := quoted_ends_ok orig
        rw [hoq, bind_ok]
        cases oq with
        | none => rfl
        | some p =>
          obtain ⟨src, dst⟩ := p
          obtain ⟨net, hnet⟩ := hoq_net src dst rfl
          simp only [uncurry]
          rw [hnet, bind_ok]
          dsimp only
          obtain ⟨v6, hv6⟩ : ∃ v6, fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
            ⟨_, DatagramsEffect.errored_ipv6_eq e⟩
          rw [hv6, bind_ok]
          cases net <;>
          (simp only [bind_ok]
           split
           · rfl
           · have hqt : ∃ qt qi, (if v6 then ok (0#u16, 0#u16) else
                 let i2 := Slice.len orig
                 if i2 >= 4#usize then do
                   let i3 ← Slice.index_usize orig 2#usize
                   let i4 ← lift (core.convert.num.FromU16U8.from i3)
                   let i5 ← i4 <<< 8#i32
                   let i6 ← Slice.index_usize orig 3#usize
                   let i7 ← lift (core.convert.num.FromU16U8.from i6)
                   let i8 ← lift (i5 ||| i7)
                   let i9 ← Slice.index_usize orig 0#usize
                   let i10 ← lift (i9 &&& 15#u8)
                   let i11 ← lift (core.convert.num.FromU16U8.from i10)
                   let i12 ← i11 * 4#u16
                   ok (i8, i12)
                 else ok (0#u16, 0#u16)) = ok (qt, qi) := by
               by_cases hv : v6
               · exact ⟨0#u16, 0#u16, by simp [hv]⟩
               · by_cases h4 : Slice.len orig >= 4#usize
                 · have h4' : 4 ≤ orig.length := by simpa [Slice.len_val, Slice.length] using h4
                   obtain ⟨o2, ho2, -⟩ := ok_of_spec (Slice.index_usize_spec orig 2#usize (by show 2 < orig.length; omega))
                   obtain ⟨o3, ho3, -⟩ := ok_of_spec (Slice.index_usize_spec orig 3#usize (by show 3 < orig.length; omega))
                   obtain ⟨o0, ho0, -⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize (by show 0 < orig.length; omega))
                   obtain ⟨sh, hsh, -⟩ := ok_of_spec
                     (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from o2) 8#i32 (by decide) (by decide))
                   have hle15 : (core.convert.num.FromU16U8.from (o0 &&& 15#u8)).val ≤ 15 := by
                     simp only [core.convert.num.FromU16U8.from, UScalar.val_and]
                     exact Nat.le_trans Nat.and_le_right (by decide)
                   obtain ⟨mul, hmul, -⟩ := ok_of_spec
                     (UScalar.mul_spec (x := core.convert.num.FromU16U8.from (o0 &&& 15#u8)) (y := 4#u16)
                       (by scalar_tac))
                   refine ⟨sh ||| core.convert.num.FromU16U8.from o3, mul, ?_⟩
                   simp only [hv, Bool.false_eq_true, ↓reduceIte, h4, ho2, ho3, ho0, hsh, hmul, lift, bind_ok]
                 · exact ⟨0#u16, 0#u16, by simp [hv, h4]⟩
             obtain ⟨qt, qi, hqt⟩ := hqt
             rw [hqt, bind_ok]
             simp only [uncurry_apply_pair]
             obtain ⟨b0, hb0, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 0#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b1, hb1, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 1#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b2, hb2, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 2#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b3, hb3, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 3#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b4, hb4, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 4#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b5, hb5, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 5#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b6, hb6, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 6#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨b7, hb7, -⟩ := ok_of_spec (Slice.index_usize_spec quoted 7#usize (by simp [Slice.length] at hge8 ⊢; omega))
             obtain ⟨s1, hs1, -⟩ := ok_of_spec
               (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from b0) 8#i32 (by decide) (by decide))
             obtain ⟨s2, hs2, -⟩ := ok_of_spec
               (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from b2) 8#i32 (by decide) (by decide))
             obtain ⟨s3, hs3, -⟩ := ok_of_spec
               (U32.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b4) 24#i32 (by decide) (by decide))
             obtain ⟨s4, hs4, -⟩ := ok_of_spec
               (U32.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b5) 16#i32 (by decide) (by decide))
             obtain ⟨s5, hs5, -⟩ := ok_of_spec
               (U32.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b6) 8#i32 (by decide) (by decide))
             simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hs1, hs2, hs3, hs4, hs5, lift, bind_ok]
             have hconn : ∀ e_ends : conn.Ends, Tcp.connection mem { s with too_big := none } e_ends = ok none := fun e_ends => by
               simp only [TcpEffect.Tcp.connection_eq]
               rw [hcl.1, bind_ok]
               exact connection_loop_closed hRows s.rows n hcl e_ends n.val 0#usize (by simp)
             rw [hconn, bind_ok])

private theorem choose_rows_cold_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize) (now : U64)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows) :
    ∃ t', Tcp.choose_rows_cold mem s now = ok (none, { s with rows := t' }) ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t' := by
  simp only [TcpEffect.Tcp.choose_rows_cold_eq]
  rw [hcl.1, bind_ok]
  let at0 : Usize := if s.turn < n then s.turn else 0#usize
  have hat0 : 0 < n.val → at0.val < n.val := by
    intro hpos; simp only [at0]; split
    · rename_i hlt; exact hlt
    · simp; exact hpos
  have hcond : (if s.turn < n then ok s.turn else ok 0#usize) = ok at0 := by
    simp only [at0]; split <;> rfl
  rw [hcond, bind_ok]
  exact choose_rows_cold_loop_closed hRows n now n.val s at0 0#usize
    (by simp) (by simpa using hat0) hcl

/-- With a reply owed on a host whose rows are all closed, `choose_len`
answers the owed head unless that head was deferred at this time below the
clock's ceiling (`hfresh`: deferred at the time `prepare` reads, the time is
at least `FAR - 1`). -/
theorem choose_len_closed_owed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize) (now : U64) (o : Owed)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (ho : Slice.index_usize (lw.view s.owed) s.owed_start = ok o)
    (hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED)
    (hfresh : s.deferred_mask = DEFERRED_OWED →
      s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) →
      seq.FAR.val - 1 ≤
        (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val)
    (reset : o.syn_mss = 0#u16) :
    let sClk := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    ∃ t' dm' da',
      Tcp.choose_len mem s now =
        ok (some (owedLen o),
          { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t' ∧
      (dm' = 0#u8 ∨ dm' = DEFERRED_OWED) := by
  have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
  have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
    rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
  have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
    rewrite [DEFERRED_OWED_eq]; decide
  have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
  have farOne : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
    rw [seq.FAR_eq]; rfl
  have farOneVal : (18446744073709551614#u64 : U64).val = seq.FAR.val - 1 := by
    rw [seq.FAR_val]; rfl
  by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
  · simp only [hgt, ↓reduceIte] at hfresh ⊢
    simp only [TcpEffect.Tcp.choose_len_eq]
    simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_ite,
      TcpLayerStepClock.clockAt_clockAt]
    rcases hdm with hdm | hdm
    · refine ⟨s.rows, 0#u8, s.deferred_at, ?_, hcl, Or.inl rfl⟩
      simp only [hpos, hdm, hgt, hm0, lift, bind_ok, uncurry_apply_pair,
        decide_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, lw.as_ref, ho]
      simp [owed_wire_len_owedLen o reset, bind_ok]
    · simp only [hpos, hdm, hgt, hne0, decide_true, Bool.true_or, ↓reduceIte, bind_ok,
        uncurry_apply_pair]
      simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
      by_cases hneq : s.deferred_at != TcpLayerStepClock.clockAt now
      · simp only [hneq, ↓reduceIte]
        simp only [TcpEffect.Tcp.clear_deferred_eq]
        simp only [hdm, hmor, hm0, lift, bind_ok, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hpos, lw.as_ref, ho]
        refine ⟨s.rows, 0#u8, seq.FAR, ?_, hcl, Or.inl rfl⟩
        simp [owed_wire_len_owedLen o reset, bind_ok]
      · -- Deferred at this time, at the clock's ceiling: the reply goes again.
        have hat : s.deferred_at = TcpLayerStepClock.clockAt now := by
          by_contra hne; exact hneq (bne_iff_ne.mpr hne)
        have hceil := hfresh hdm hat
        have hneq' : (s.deferred_at != TcpLayerStepClock.clockAt now) = false := by simp [hat]
        simp only [hneq', Bool.false_eq_true, ↓reduceIte, hpos, hdm, hmoo, hne0, lift, bind_ok]
        obtain ⟨t', hcold, hcl'⟩ := choose_rows_cold_closed hRows
          ({ s with deferred_mask := DEFERRED_OWED, clock := TcpLayerStepClock.clockAt now } :
            Tcp M Bf Rn Rw Ow) n (TcpLayerStepClock.clockAt now) hcl
        have hnb : ¬ (TcpLayerStepClock.clockAt now < 18446744073709551614#u64) := by
          intro hlt
          have : (TcpLayerStepClock.clockAt now).val < (18446744073709551614#u64 : U64).val := hlt
          omega
        refine ⟨t', DEFERRED_OWED, s.deferred_at, ?_, hcl', Or.inr rfl⟩
        rw [hcold, bind_ok]
        simp only [farOne, bind_ok, hnb, ↓reduceIte, lw.as_ref, ho]
        simp [ho, owed_wire_len_owedLen o reset, bind_ok]
  · simp only [hgt, ↓reduceIte] at hfresh ⊢
    simp only [TcpEffect.Tcp.choose_len_eq]
    simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_ite,
      TcpLayerStepClock.clockAt_clockAt]
    rcases hdm with hdm | hdm
    · refine ⟨s.rows, 0#u8, s.deferred_at, ?_, hcl, Or.inl rfl⟩
      simp only [hpos, hdm, hgt, hm0, lift, bind_ok, uncurry_apply_pair,
        decide_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, lw.as_ref, ho]
      simp [owed_wire_len_owedLen o reset, bind_ok]
    · simp only [hpos, hdm, hgt, hne0, decide_true, Bool.true_or, ↓reduceIte, bind_ok,
        uncurry_apply_pair]
      simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
      by_cases hneq : s.deferred_at != s.clock
      · simp only [hneq, ↓reduceIte]
        simp only [TcpEffect.Tcp.clear_deferred_eq]
        simp only [hdm, hmor, hm0, lift, bind_ok, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hpos, lw.as_ref, ho]
        refine ⟨s.rows, 0#u8, seq.FAR, ?_, hcl, Or.inl rfl⟩
        simp [owed_wire_len_owedLen o reset, bind_ok]
      · have hat : s.deferred_at = s.clock := by
          by_contra hne; exact hneq (bne_iff_ne.mpr hne)
        have hceil := hfresh hdm hat
        have hneq' : (s.deferred_at != s.clock) = false := by simp [hat]
        simp only [hneq', Bool.false_eq_true, ↓reduceIte, hpos, hdm, hmoo, hne0, lift, bind_ok]
        obtain ⟨t', hcold, hcl'⟩ := choose_rows_cold_closed hRows s n s.clock hcl
        have hnb : ¬ (s.clock < 18446744073709551614#u64) := by
          intro hlt
          have : s.clock.val < (18446744073709551614#u64 : U64).val := hlt
          omega
        refine ⟨t', s.deferred_mask, s.deferred_at, ?_, hcl', Or.inr hdm⟩
        rw [hcold, bind_ok]
        simp only [farOne, bind_ok, hnb, ↓reduceIte, lw.as_ref, ho]
        simp [ho, owed_wire_len_owedLen o reset, bind_ok]

/-- With the head owed reset deferred at this time (`DEFERRED_OWED`,
`deferred_at` the clock `prepare` reads) below the clock's ceiling, a host
whose rows are all closed offers nothing: the deferred reset waits for the
time to move on or for `unblocked`. -/
theorem choose_len_closed_owed_held {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize) (now : U64)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (hdm : s.deferred_mask = DEFERRED_OWED)
    (hat : s.deferred_at =
      (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock))
    (hbelow : (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now
      else s.clock).val < seq.FAR.val - 1) :
    let sClk := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    ∃ t',
      Tcp.choose_len mem s now = ok (none, { sClk with rows := t', prepared := .Nothing }) ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t' := by
  have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
    rewrite [DEFERRED_OWED_eq]; decide
  have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
  have farOne : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
    rw [seq.FAR_eq]; rfl
  have farOneVal : (18446744073709551614#u64 : U64).val = seq.FAR.val - 1 := by
    rw [seq.FAR_val]; rfl
  by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
  · simp only [hgt, ↓reduceIte] at hat hbelow ⊢
    simp only [TcpEffect.Tcp.choose_len_eq]
    simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_ite,
      TcpLayerStepClock.clockAt_clockAt]
    have hneq : (s.deferred_at != TcpLayerStepClock.clockAt now) = false := by simp [hat]
    simp only [hpos, hdm, hgt, hne0, decide_true, Bool.true_or, ↓reduceIte, bind_ok,
      uncurry_apply_pair]
    simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, hpos, hdm, hmoo,
      hne0, lift, bind_ok]
    obtain ⟨t', hcold, hcl'⟩ := choose_rows_cold_closed hRows
      ({ s with deferred_mask := DEFERRED_OWED, clock := TcpLayerStepClock.clockAt now } :
        Tcp M Bf Rn Rw Ow) n (TcpLayerStepClock.clockAt now) hcl
    have hb : TcpLayerStepClock.clockAt now < 18446744073709551614#u64 := by
      show (TcpLayerStepClock.clockAt now).val < (18446744073709551614#u64 : U64).val
      omega
    refine ⟨t', ?_, hcl'⟩
    rw [hcold, bind_ok]
    simp only [farOne, bind_ok, hb, ↓reduceIte]
    rfl
  · simp only [hgt, ↓reduceIte] at hat hbelow ⊢
    simp only [TcpEffect.Tcp.choose_len_eq]
    simp only [TcpLayerStepClock.clock_at_eq, bind_ok, TcpLayerStepClock.step_clock_ite,
      TcpLayerStepClock.clockAt_clockAt]
    have hneq : (s.deferred_at != s.clock) = false := by simp [hat]
    simp only [hpos, hdm, hgt, hne0, decide_true, Bool.true_or, ↓reduceIte, bind_ok,
      uncurry_apply_pair]
    simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, hpos, hdm, hmoo,
      hne0, lift, bind_ok]
    obtain ⟨t', hcold, hcl'⟩ := choose_rows_cold_closed hRows s n s.clock hcl
    have hb : s.clock < 18446744073709551614#u64 := by
      show s.clock.val < (18446744073709551614#u64 : U64).val
      omega
    refine ⟨t', ?_, hcl'⟩
    rw [hcold, bind_ok]
    simp only [farOne, bind_ok, hb, ↓reduceIte]
    simp [hdm]

/-! ### Stepping `take_with_ce` on all-closed rows -/

private theorem take_falls_to_general {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (now : U64) :
    Tcp.take mem s net bytes syns now =
      Tcp.take_general mem s net bytes syns false now := by
  let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
  let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    rw [TcpLayerStepClock.step_clock_ite]; by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [now1, sClk, hgt]
  have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
  have hcl1 : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n sClk.rows := hsClk_rows ▸ hcl
  have htg_idem : Tcp.take_general mem sClk net bytes syns false now1 =
      Tcp.take_general mem s net bytes syns false now := by
    rw [TcpLayerTakeGeneral.take_general_step mem s, ← TcpLayerStepClock.stepped_eq]; rfl
  have hclk1 : sClk.clock = now1 := by dsimp only [sClk, now1]; split <;> rfl
  simp only [TcpEffect.Tcp.take_eq]
  rw [hsc, bind_ok]
  simp only [uncurry_apply_pair]
  rw [← htg_idem, TcpLayerTakeGeneralLooked.take_general_eq_looked mem sClk now1 net bytes syns false hclk1]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hge : 20 ≤ bytes.length := by
      have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
    have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length → ∃ w, be32 bytes at' = ok w := by
      intro at' hlt'
      have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
      rw [eq]
      obtain ⟨w, hw, -⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
      exact ⟨w, hw⟩
    obtain ⟨w0, hw0⟩ := hbe 0#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    obtain ⟨w1, hw1⟩ := hbe 4#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w2, hw2⟩ := hbe 8#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w3, hw3⟩ := hbe 12#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    obtain ⟨w4, hw4⟩ := hbe 16#usize (by simp [Slice.length] at hge ⊢; omega)
    have hi4_le : (UScalar.cast .Usize i4).val * 4 ≤ UScalar.max .Usize := by
      rw [usize_max_eq]
      have hw3b : w3.val < 2 ^ 32 := by have := w3.hBounds; simpa using this
      have hi4_lt : i4.val < 16 := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]; simp; omega
      have hcast : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]
        rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
    obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i4) (y := 4#usize)
      (by simpa using hi4_le))
    simp only [hw0, hi2, hw1, hw2, hw3, hi4, hi5, hw4, hhlen, lift, bind_ok]
    have hite : ∀ {P : Prop} [Decidable P] {a b : Result (Arrived × Tcp M Bf Rn Rw Ow)},
        a = b → (if P then a else b) = b := fun {P _ a b} h => by by_cases hP : P <;> simp [hP, h]
    apply hite
    rw [TcpLayerFlow.find_filed_none_of_find_for (at_ := 0#usize)
      (Or.inl (find_for_closed hRows sClk n hcl1 _ _ _)), bind_ok]
    simp only [TcpEffect.Tcp.take_unfiled_eq]
    simp only [hw0, hi2, hw1, hw2, hw3, hi4, hi5, hw4, hhlen, lift, bind_ok]
    rw [find_for_closed hRows sClk n hcl1, bind_ok]
    exact TcpLayerTakeGeneralLooked.looked_missing mem sClk net bytes syns false now1 0#u32
      (fun _ _ => find_for_closed hRows sClk n hcl1 _ _ _)
  · simp only [h20, ↓reduceIte]

theorem take_with_ce_falls_to_general {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) :
    Tcp.take_with_ce mem s net bytes syns ce now =
      Tcp.take_general mem s net bytes syns ce now := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq]
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact take_falls_to_general hRows s n hcl net bytes syns now
  · simp only [↓reduceIte]

end TcpLayerTop
