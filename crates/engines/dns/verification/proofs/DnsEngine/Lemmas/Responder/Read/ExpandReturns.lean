import DnsEngine.Effect.Lib.Climb
import DnsEngine.Lemmas.Names.Wire
import DnsEngine.Lemmas.Responder.Echo

/-! # `expand` returns

The octets of a message may say anything: a pointer may lead to itself, or to octets that are no name. `expand` counts its steps, and gives up
after as many as the message has octets (`expand_returns`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Read DnsNameWire

set_option autoImplicit false

namespace DnsResponderEcho

theorem expand_returns {m : Slice U8} (short : m.length < Usize.max) (start : Usize) (st : Slice U8) :
    ∃ len st1, responder.read.expand m start st 0#usize = ok (len, st1) := by
  suffices walk : ∀ hops here len : Usize, ∀ st, len.val ≤ 255 → ∃ r, Expand m 0#usize here len hops st r from
    let ⟨_, walk⟩ := walk 0#usize start 0#usize st (Nat.zero_le _)
    ⟨_, _, (expand_effect ..).mpr ⟨short, walk⟩⟩
  refine DnsEffect.Lib.climb (n := m.length + 1) short (fun _ over _ _ _ _ => ⟨_, .spent over⟩)
    fun hops next fuel isNext rest here len st few => ?_
  obtain ⟨tag, read, -⟩ := names_octet m here
  by_cases pointer : 192 ≤ tag.val
  · have inside : here.val < m.length := by
      by_contra outside
      rw [DnsEffect.Responder.Names.octet_of_ge (by omega), ok.injEq] at read
      subst read
      exact absurd pointer (by decide)
    obtain ⟨after, isAfter⟩ := usize_at (here.val + 1) (by omega)
    obtain ⟨low, readLow, -⟩ := names_octet m after
    obtain ⟨target, isTarget⟩ := usize_at (tag.val % 64 * 256 + low.val) (by scalar_tac)
    have leads : PointerTo m here tag target := .read pointer isAfter readLow isTarget
    by_cases behind : target.val < here.val
    · obtain ⟨_, walk⟩ := rest target len st few
      exact ⟨_, .back fuel read leads behind isNext walk⟩
    · exact ⟨_, .forward fuel read leads (by omega)⟩
  by_cases wide : 63 < tag.val
  · exact ⟨_, .wide fuel read (by omega) wide⟩
  obtain ⟨total, isTotal⟩ := usize_at (len.val + tag.val + 1) (by scalar_tac)
  by_cases over : 255 < total.val
  · exact ⟨_, .long fuel read (by omega) isTotal (by rwa [DnsEffect.Responder.Names.NAME_MAX_val])⟩
  obtain ⟨size, isSize⟩ := usize_at (tag.val + 1) (by scalar_tac)
  obtain ⟨copied, st1, copy, fits, -⟩ := copy_spec m st here size len st.property m.property
  have copy : Copy m 0#usize here len st tag total size copied st1 :=
    .run (by omega) isTotal (by rw [DnsEffect.Responder.Names.NAME_MAX_val]; omega) isSize (Nat.zero_add _).symm copy
  cases copied with
  | false => exact ⟨_, .unfit fuel read copy⟩
  | true =>
    by_cases root : tag = 0#u8
    · exact ⟨_, .root fuel read copy root⟩
    · have := (fits.mp rfl).1
      obtain ⟨here1, isHere1⟩ := usize_at (here.val + size.val) (by omega)
      obtain ⟨_, walk⟩ := rest here1 total st1 (by omega)
      exact ⟨_, .label fuel read copy root isHere1 isNext walk⟩

end DnsResponderEcho
