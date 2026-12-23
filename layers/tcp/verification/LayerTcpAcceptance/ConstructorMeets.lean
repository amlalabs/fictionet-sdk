import LayerTcpAcceptance.Constructor

/-! # The constructor gives a host exactly when it must

`startTcp_gives_hosts`: `GivesHosts startTcp`, the statement of `LayerTcpAcceptance/Constructor.lean`.
`TcpTop.startTcp_some_iff` says the same with `TcpTop.Fits`; `fits_iff_taken` shows that on lawful
storage whose row table says how many places it has, `Fits` and `Taken` are one rule. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpTop
open TcpProtoSpec.HostCalls (tcpShiftFor)

set_option autoImplicit false

namespace TcpLayerAcceptance

private theorem shift_go_le (octets : Nat) {s : Nat} (least : s < 14) (from_ : Nat) :
    tcpShiftFor.go octets from_ ≤ s ↔ from_ ≤ s ∧ octets ≤ 65535 * 2 ^ s := by
  fun_induction tcpShiftFor.go octets from_ with
  | case1 k over => omega
  | case2 k _ fits =>
    rw [ge_iff_le, Nat.shiftLeft_eq] at fits
    exact ⟨fun le => ⟨le, fits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))⟩, And.left⟩
  | case3 k _ short next =>
    rw [ge_iff_le, Nat.shiftLeft_eq] at short
    rw [next]
    refine and_congr_left fun fits => ⟨Nat.le_of_succ_le, fun le => ?_⟩
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact lt
    · exact absurd fits short

private theorem shift_go_most (octets from_ : Nat) : tcpShiftFor.go octets from_ ≤ 14 := by
  fun_induction tcpShiftFor.go octets from_ <;> omega

private theorem same_scale_iff (a b : Nat) :
    tcpShiftFor a = tcpShiftFor b ↔ ∀ s < 14, a ≤ 65535 * 2 ^ s ↔ b ≤ 65535 * 2 ^ s := by
  have le (n : Nat) {s : Nat} (small : s < 14) : tcpShiftFor n ≤ s ↔ n ≤ 65535 * 2 ^ s :=
    (shift_go_le n small 0).trans (and_iff_right (Nat.zero_le s))
  constructor
  · intro same s small
    rw [← le a small, ← le b small, same]
  · intro all
    have mostA : tcpShiftFor a ≤ 14 := shift_go_most a 0
    have mostB : tcpShiftFor b ≤ 14 := shift_go_most b 0
    have each (s : Nat) (small : s < 14) : tcpShiftFor a ≤ s ↔ tcpShiftFor b ≤ s := by
      rw [le a small, le b small]; exact all s small
    have one := each (tcpShiftFor a)
    have two := each (tcpShiftFor b)
    omega

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem row_fits_iff_taken (laws : TcpStorageLaws mem) (config : memory.Config)
    (row : conn.Conn Bf Rn) : RowFits mem config row ↔ RowTaken mem config row := by
  constructor
  · intro fits
    obtain ⟨receive, _, receiveRead, _⟩ := laws.buf row.recv_buffer.storage
    obtain ⟨send, _, sendRead, _⟩ := laws.buf row.send_buffer.storage
    obtain ⟨early, _, earlyRead, _⟩ := laws.runs row.early.rows
    obtain ⟨sacked, _, sackedRead, _⟩ := laws.runs row.sacked.rows
    obtain ⟨least, most, scale⟩ := fits.receive receive receiveRead
    exact
      { receive := ⟨receive, receiveRead, least, most, (same_scale_iff _ _).mp scale⟩
        send := ⟨send, sendRead, fits.send send sendRead⟩
        early := ⟨early, earlyRead, fits.early early earlyRead⟩
        sacked := ⟨sacked, sackedRead, fits.sacked sacked sackedRead⟩ }
  · intro taken
    obtain ⟨receive, receiveRead, least, most, scale⟩ := taken.receive
    obtain ⟨send, sendRead, sends⟩ := taken.send
    obtain ⟨early, earlyRead, earlies⟩ := taken.early
    obtain ⟨sacked, sackedRead, sackeds⟩ := taken.sacked
    refine
      { receive := fun b read => ?_, send := fun b read => ?_
        early := fun r read => ?_, sacked := fun r read => ?_ }
    · obtain rfl := Library.ok_inj (receiveRead.symm.trans read)
      exact ⟨least, most, (same_scale_iff _ _).mpr scale⟩
    · obtain rfl := Library.ok_inj (sendRead.symm.trans read)
      exact sends
    · obtain rfl := Library.ok_inj (earlyRead.symm.trans read)
      exact earlies
    · obtain rfl := Library.ok_inj (sackedRead.symm.trans read)
      exact sackeds

theorem fits_iff_taken (laws : TcpStorageLaws mem) (counts : Counts mem) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) : Fits mem config arenas ↔ Taken mem config arenas := by
  obtain ⟨places, counted⟩ := counts arenas.rows
  obtain ⟨owed, _, owedRead, _⟩ := laws.owed arenas.owed
  constructor
  · intro fits
    exact
      { receive_bytes := fits.receive_bytes
        send_bytes := fits.send_bytes
        rows := ⟨places, counted, fits.places places counted, fun i below row read =>
          (row_fits_iff_taken laws config row).mp (fits.rows places counted i below row read)⟩
        resets := ⟨owed, owedRead, fits.owed owed owedRead⟩ }
  · intro taken
    obtain ⟨_, taken_count, enough, rows⟩ := taken.rows
    obtain rfl := Library.ok_inj (counted.symm.trans taken_count)
    obtain ⟨_, taken_owed, resets⟩ := taken.resets
    obtain rfl := Library.ok_inj (owedRead.symm.trans taken_owed)
    refine
      { receive_bytes := taken.receive_bytes, send_bytes := taken.send_bytes
        places := fun n read => ?_, owed := fun o read => ?_, rows := fun n read i below row found => ?_ }
    · obtain rfl := Library.ok_inj (counted.symm.trans read)
      exact enough
    · obtain rfl := Library.ok_inj (owedRead.symm.trans read)
      exact resets
    · obtain rfl := Library.ok_inj (counted.symm.trans read)
      exact (row_fits_iff_taken laws config row).mpr (rows i below row found)

/-- **The constructor returns on every input and gives a host exactly for what must be taken.** -/
theorem startTcp_gives_hosts : GivesHosts startTcp := by
  intro _ _ _ _ _ mem laws counts c
  obtain ⟨o, made, fits⟩ := startTcp_some_iff mem laws counts c
  exact ⟨o, made, fits.trans (fits_iff_taken laws counts c.config c.arenas)⟩

end TcpLayerAcceptance
