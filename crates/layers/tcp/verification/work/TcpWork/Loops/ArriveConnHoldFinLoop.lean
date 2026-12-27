import FictionetLayerTcpCounted.arrive_Conn_hold_fin_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `arrive.Conn.hold_fin_loop`

One index a round below `r6.len`: at most `3` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.hold_fin_loop_rounds_le {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst
    : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B
    (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (s : conn.State) (b
    : Bool) (i : conn.Idle) (r : conn.Resend) (ka : conn.KeepAlive) (i1 : Std.U32) (i2 : Std.U8)
    (b1 : Bool) (i3 : Std.U16) (i4 : Std.U64) (i5 : Std.U64) (e : conn.Ends) (i6 : Std.U64) (i7 :
    Std.Usize) (a : conn.Agreed) (t : conn.Timers) (s1 : conn.Sending) (next : Std.U64) (i8 :
    Std.U64) (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U8) (b2 : Bool) (c : congestion.Congestion)
    (waitV6 : Std.U128) (t1 : fictionet_core.rtt.Tcp) (o : Option Std.U64) (tc : fictionet_core.rtt.TcpConfig) (o1 :
    conn.Opened) (i12 : conn.Isn) (i13 : Std.U8) (a1 : conn.Answered) (b3 : Bool) (i14 : Std.U64)
    (idleTimeoutFrom : Std.U64) (i15 : Std.U64) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64) (en : Option user.CallError) (o2 : Option
    fictionet_interface_datagrams.IcmpMessage) (rl : conn.RetransLimits) (kr : conn.KarnRtt) (cl :
    conn.ChallengeLimit) (es : conn.EcnState) (sc : conn.SendCold) (i20 : Std.U64) (b4 : Bool) (i21
    : Std.Usize) (i22 : Std.U64) (a2 : Array Std.U64 4#usize) (i23 : Std.Usize) (kept : Std.U64)
    (i24 : Std.U64) (c1 : conn.Cc) (i25 : Std.U64) (o3 : Option conn.RecoveryExit) (s2 :
    conn.Settings) (tc1 : fictionet_core.rtt.TcpConfig) (b5 : Bool) (b6 : Bool) (b7 : Bool) (i26 :
    Std.U64) (b8 : conn.Bound) (o4 : Option Std.U16) (r1 : conn.Reset) (i27 : Std.U64) (r2 :
    conn.Reports) (rs : conn.ReopenState) (r3 : assemble.Runs E) (f : flight.Flight E) (r4 :
    ring.Ring B) (r5 : ring.Ring B) (r6 : assemble.Runs E) («at» : Std.U64) (i28 : Std.Usize) :
    Bounded (arrive.Conn.hold_fin_loop coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
        coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst s b i r ka i1 i2 b1 i3 i4 i5 e
        i6 i7 a t s1 next i8 i9 i10 i11 b2 c waitV6 t1 o tc o1 i12 i13 a1 b3 i14 idleTimeoutFrom i15 i16 i17 i18 en o2 rl
        kr cl es sc i20 b4 i21 i22 a2 i23 kept i24 c1 i25 o3 s2 tc1 b5 b6 b7 i26 b8 o4 r1 i27 r2 rs
        r3 f r4 r5 r6 «at» i28) (((r6.len).val - i28.val) * 3) := by
  generalize hk : (r6.len).val - i28.val = k
  induction k using Nat.strong_induction_on generalizing s b i r ka i1 i2 b1 i3 i4 i5 e i6 i7 a t
      s1 next i8 i9 i10 i11 b2 c waitV6 t1 o tc o1 i12 i13 a1 b3 i14 idleTimeoutFrom i15 i16 i17 i18 en o2 rl kr cl es sc
      i20 b4 i21 i22 a2 i23 kept i24 c1 i25 o3 s2 tc1 b5 b6 b7 i26 b8 o4 r1 i27 r2 rs r3 f r4 r5
      «at» i28 with
  | _ k ih =>
  subst hk
  rw [arrive.Conn.hold_fin_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i28 (r6.len) (by scalar_tac)
    have IH : ∀ s b i r ka i1 i2 b1 i3 i4 i5 e i6 i7 a t s1 next i8 i9 i10 i11 b2 c waitV6 t1 o tc o1 i12
        i13 a1 b3 i14 idleTimeoutFrom i15 i16 i17 i18 en o2 rl kr cl es sc i20 b4 i21 i22 a2 i23 kept i24 c1 i25
        o3 s2 tc1 b5 b6 b7 i26 b8 o4 r1 i27 r2 rs r3 f r4 r5 «at», Bounded
        (arrive.Conn.hold_fin_loop coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
        coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst s b i r ka i1 i2 b1 i3 i4 i5 e
        i6 i7 a t s1 next i8 i9 i10 i11 b2 c waitV6 t1 o tc o1 i12 i13 a1 b3 i14 idleTimeoutFrom i15 i16 i17 i18 en o2 rl
        kr cl es sc i20 b4 i21 i22 a2 i23 kept i24 c1 i25 o3 s2 tc1 b5 b6 b7 i26 b8 o4 r1 i27 r2 rs
        r3 f r4 r5 r6 «at» nxt) (((r6.len).val - nxt.val) * 3) :=
      fun s b i r ka i1 i2 b1 i3 i4 i5 e i6 i7 a t s1 next i8 i9 i10 i11 b2 c waitV6 t1 o tc o1 i12 i13 a1
          b3 i14 idleTimeoutFrom i15 i16 i17 i18 en o2 rl kr cl es sc i20 b4 i21 i22 a2 i23 kept i24 c1 i25 o3 s2
          tc1 b5 b6 b7 i26 b8 o4 r1 i27 r2 rs r3 f r4 r5 «at» => ih _ (by scalar_tac) s b i r ka i1
          i2 b1 i3 i4 i5 e i6 i7 a t s1 next i8 i9 i10 i11 b2 c waitV6 t1 o tc o1 i12 i13 a1 b3 i14 idleTimeoutFrom i15
          i16 i17 i18 en o2 rl kr cl es sc i20 b4 i21 i22 a2 i23 kept i24 c1 i25 o3 s2 tc1 b5 b6
          b7 i26 b8 o4 r1 i27 r2 rs r3 f r4 r5 «at» nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
