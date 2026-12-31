import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::declined_sound`, the one place proofs read it

`declined_sound rows now`: the declined rows a restart restores are rows
the server writes: none marked after the clock, and no row's address held by
an earlier row (`declined_row` over the rows before it finds none).

Form: `declined_sound_scans`, over the reason `declinedRefusal` gives of a
row, and `declinedRefusal_none`, what a row it passes meets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Why `declined_sound` refuses the rows at row `i`. -/
def declinedRefusal (rows : Slice server.Declined) (now : U64) (i : Usize)
    (hi : i.val < rows.val.length) :
    Result (Option (core.result.Result Unit server.builder.BuildError)) :=
  if rows.val[i.val].at_s > now then ok (some (.Err (.Declined i .Future)))
  else do
    let same ← server.table.declined_row rows i (num rows.val[i.val].address)
    ok (same.map fun row => .Err (.Declined i (.SameAddress row)))

theorem declinedRefusal_none {rows : Slice server.Declined} {now : U64} {i : Usize}
    {hi : i.val < rows.val.length} (h : declinedRefusal rows now i hi = ok none) :
    ¬ rows.val[i.val].at_s > now ∧
      server.table.declined_row rows i (num rows.val[i.val].address) = ok none := by
  unfold declinedRefusal at h
  split at h
  · simp at h
  next marked =>
  obtain ⟨_ | row, alone, h⟩ := bind_ok_iff.1 h
  · exact ⟨marked, alone⟩
  · simp at h

/-- The effect lemma of `table::declined_sound`. -/
theorem declined_sound_scans (rows : Slice server.Declined) (now : U64) :
    Scans rows.val.length (declinedRefusal rows now) (.Ok ())
      (server.table.declined_sound rows now) :=
  scans rows.property (server.table.declined_sound_loop rows now)
    (fun i z hi hz => by
      rw [server.table.declined_sound_loop]
      simp only [(len_lt rows i).2 hi, ↓reduceIte, index_ok rows i hi, bind_ok, hz,
        DhcpAddress.to_bits_eq, declinedRefusal]
      split
      · simp
      · simp only [Std.bind_assoc]
        refine bind_same _ fun r => ?_
        cases r <;> simp)
    (fun i hi => by
      rw [server.table.declined_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
