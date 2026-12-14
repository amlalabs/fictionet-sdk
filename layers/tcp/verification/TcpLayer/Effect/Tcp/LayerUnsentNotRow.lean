import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.TooLargeChosen

/-! # `Tcp::unsent` when `prepare` chose no row

A size refusal reaches `too_large_chosen`, which lowers a row's segment size
only when the chosen segment is a row's. For the owed head reset, or for no
chosen segment, every refusal is `unsent_chosen`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- With no row chosen, `unsent` is `unsent_chosen` whatever the refusal. -/
theorem Tcp.layer_unsent_not_row
    {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (why : fictionet_interface_datagrams.SendRefusal)
    (notRow : ∀ r, s.prepared ≠ .Row r) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why =
      Tcp.unsent_chosen mem s now := by
  rw [Tcp.layer_unsent_eq]
  cases why with
  | Arguments | NoRoute | LocalNetwork => rfl
  | AddressUnreachable6 =>
    cases prepared : s.prepared with
    | Nothing | Reset =>
      cases s
      simp only at prepared
      subst_vars
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
    | Row r => exact absurd prepared (notRow r)
  | TooLarge limit =>
    show Tcp.too_large_chosen mem s now (.Segment limit) = _
    rw [Tcp.too_large_chosen_eq]
    cases prepared : s.prepared with
    | Nothing | Reset => rfl
    | Row r => exact absurd prepared (notRow r)

end TcpEffect
