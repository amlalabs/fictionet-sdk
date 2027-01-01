import TcpLayer.Effect.Tcp.GrowSent
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Tcp.ResolutionFailure

/-! # `Tcp::unsent` when `prepare` chose no row

A size refusal reaches `too_large_chosen`, which lowers a row's segment size
only when the chosen segment is a row's. For the owed head reset, or for no
chosen segment, every refusal is `unsent_chosen`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- With no row chosen, a refusal is `unsent_chosen` whatever it says. -/
theorem Tcp.refused_not_row
    {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (why : fictionet_interface_datagrams.SendRefusal)
    (notRow : ∀ r, s.prepared ≠ .Row r) :
    Tcp.refusedChosen mem s now why = Tcp.unsent_chosen mem s now := by
  unfold Tcp.refusedChosen
  cases why with
  | LocalNetwork => rfl
  | Arguments | NoRoute =>
    cases prepared : s.prepared with
    | Nothing | Reset => rfl
    | Row r => exact absurd prepared (notRow r)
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

/-- With no row chosen, `unsent` is `unsent_chosen` whatever the refusal. -/
theorem Tcp.layer_unsent_not_row
    {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (why : fictionet_interface_datagrams.SendRefusal)
    (notRow : ∀ r, s.prepared ≠ .Row r) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why =
      Tcp.unsent_chosen mem s now := by
  simp only [Tcp.layer_unsent_eq, Tcp.refused_not_row mem s now why notRow, Tcp.grow_sent_none mem _ notRow]
  exact Std.bind_pure _

/-- A terminal IPv6 refusal records the failure on the actual selected row
before sending it down the same refusal path as the other terminal outcomes. -/
theorem Tcp.refused_unreachable_row
    {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    (selected : s.prepared = .Row i)
    (edit : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, put)) :
    Tcp.refusedChosen mem s now .AddressUnreachable6 =
      Tcp.unsent_chosen mem
        { s with
          rows := put (some (failedResolutionRow row))
          reports_owed := s.reports_owed || (failedResolutionRow row).reports.pending } now := by
  simp only [Tcp.refusedChosen, selected, edit, conn_resolution_failed_v6_eq, Std.bind_ok, Std.uncurry_apply_pair]

end TcpEffect
