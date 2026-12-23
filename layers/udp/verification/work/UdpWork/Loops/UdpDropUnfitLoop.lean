import FictionetLayerUdpCounted.Udp_refuse
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Udp_drop_unfit_loop

/-! # Rounds of `Udp.drop_unfit_loop`

One row a round: its first datagram, `fits_family`, and `refuse` once: at most `13` steps a round.
    -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.drop_unfit_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type
    _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (i :
    Std.Usize) (i1 : Std.Usize) (i2 : Std.U32) (i3 : Std.U128) (t1 : Clause0_Addresses) (i4 :
    Std.Usize) (i5 : Std.Usize) (o : Option fictionet_interface_datagrams.SendRefusal) (i6 :
    Std.Usize) (a : Array Std.U8 32#usize) (i7 : Std.U64) (i8 : Std.U64) (bm : BootstrapMode
    M) (tooBig : Option fictionet_interface_datagrams.TooBig) (config : memory.Config) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Udp.drop_unfit_loop memoryMemoryInst t i i1 i2 i3 t1 i4 i5 o i6 a i7 i8 bm tooBig config count «at»)
        (((count).val - «at».val) * 13 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t i i1 i2 i3 t1 i4 i5 o i6 a i7 i8 bm tooBig config «at»
      with
  | _ k ih =>
  subst hk
  rw [Udp.drop_unfit_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t i i1 i2 i3 t1 i4 i5 o i6 a i7 i8 bm tooBig config, Bounded (Udp.drop_unfit_loop
        memoryMemoryInst t i i1 i2 i3 t1 i4 i5 o i6 a i7 i8 bm tooBig config count nxt) (((count).val - nxt.val)
        * 13 + 0) :=
      fun t i i1 i2 i3 t1 i4 i5 o i6 a i7 i8 bm tooBig config => ih _ (by scalar_tac) t i i1 i2 i3 t1 i4 i5 o i6
          a i7 i8 bm tooBig config nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
