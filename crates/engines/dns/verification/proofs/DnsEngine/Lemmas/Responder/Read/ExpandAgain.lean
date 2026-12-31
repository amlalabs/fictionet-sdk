import DnsEngine.Lemmas.Responder.Echo

/-! # `expand` does not read the buffer

Whether a name is expanded, and how long it is, depends on the message and on the length of the buffer, and not on what the buffer holds
(`expand_again`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Responder.Read

set_option autoImplicit false

namespace DnsResponderEcho

theorem copy_again {m : Slice U8} {dst here len total size : Usize} {st st1 st' : Slice U8} {tag : U8} {copied : Bool}
    (copy : Copy m dst here len st tag total size copied st1) (same : st'.length = st.length) :
    ∃ st1', Copy m dst here len st' tag total size copied st1' ∧ st1'.length = st1.length := by
  cases copy with
  | run short sum within sized at_ copy =>
  cases (DnsEffect.Responder.Names.copy_effect ..).mp copy with
  | refused misfit =>
    exact ⟨st', .run short sum within sized at_ ((DnsEffect.Responder.Names.copy_effect ..).mpr (.refused (same ▸ misfit))), same⟩
  | copied fitsX fitsOut written =>
    have fitsOut' := same ▸ fitsOut
    have length := DnsEffect.Responder.Names.copied_length m.val st'.val here.val _ size.val fitsX fitsOut'
    refine ⟨.from _ (length ▸ st'.property), .run short sum within sized at_
      ((DnsEffect.Responder.Names.copy_effect ..).mpr (.copied fitsX fitsOut' (Slice.from_val _ _))), ?_⟩
    simp only [Slice.length] at same ⊢
    rw [Slice.from_val, length, written, DnsEffect.Responder.Names.copied_length _ _ _ _ _ fitsX fitsOut, same]

theorem walk_again {m : Slice U8} {dst here len hops : Usize} {st : Slice U8} {r : Option Usize × Slice U8}
    (run : Expand m dst here len hops st r) : ∀ {st' : Slice U8}, st'.length = st.length → ∃ st1, Expand m dst here len hops st' (r.1, st1) := by
  induction run with
  | spent over => exact fun _ => ⟨_, .spent over⟩
  | forward fuel read leads ahead => exact fun _ => ⟨_, .forward fuel read leads ahead⟩
  | back fuel read leads behind step _ rest => exact fun same => (rest same).imp fun _ => .back fuel read leads behind step
  | wide fuel read notPointer wide => exact fun _ => ⟨_, .wide fuel read notPointer wide⟩
  | long fuel read short sum over => exact fun _ => ⟨_, .long fuel read short sum over⟩
  | unfit fuel read copy => exact fun same => (copy_again copy same).imp fun _ again => .unfit fuel read again.1
  | root fuel read copy zero => exact fun same => (copy_again copy same).imp fun _ again => .root fuel read again.1 zero
  | label fuel read copy nonzero next step _ rest =>
    intro _ same
    obtain ⟨_, copy, same⟩ := copy_again copy same
    exact (rest same).imp fun _ => .label fuel read copy nonzero next step

theorem expand_again {m : Slice U8} {start : Usize} {st st' st1 st1' : Slice U8} {len len' : Option Usize}
    (run : responder.read.expand m start st 0#usize = ok (len, st1)) (run' : responder.read.expand m start st' 0#usize = ok (len', st1'))
    (same : st'.length = st.length) : len' = len := by
  obtain ⟨short, walk⟩ := (expand_effect ..).mp run
  obtain ⟨_, walk⟩ := walk_again walk same
  exact congrArg Prod.fst (DnsEffect.Lib.ok_inj (run'.symm.trans ((expand_effect ..).mpr ⟨short, walk⟩)))

end DnsResponderEcho
