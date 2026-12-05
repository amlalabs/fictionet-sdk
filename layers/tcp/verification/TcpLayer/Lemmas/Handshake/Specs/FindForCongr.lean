import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec

/-! # `Tcp.find_for` reads only the rows

`find_for` answers from the row count and the row in each slot: two hosts whose
rows read the same in every slot, with the same count, select the same row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSpecs

open TcpLayerScoreboard (ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem find_for_loop_congr {mem : memory.Memory M Bf Rn Rw Ow} {t t' : Rw}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize) :
    ∀ (fuel : Nat) (listener at_ : Usize), count.val - at_.val ≤ fuel →
      Tcp.find_for_loop mem t' net sp dp count listener at_ =
        Tcp.find_for_loop mem t net sp dp count listener at_ := by
  intro fuel
  induction fuel with
  | zero =>
    intro listener at_ hfuel
    have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    unfold Tcp.find_for_loop
    simp only [hge, ↓reduceIte]
  | succ fuel ih =>
    intro listener at_ hfuel
    unfold Tcp.find_for_loop
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte, hrow at_]
      have hat : at_.val < count.val := hlt
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
        (by have := count.hBounds; simp; scalar_tac))
      have hat1_eq : at1.val = at_.val + 1 := by simpa using hat1v
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at_
      simp only [ho, bind_ok]
      · cases o with
        | none => simp only [hat1, bind_ok]; exact ih listener at1 (by omega)
        | some row =>
          simp only
          obtain ⟨m, hm, -, -⟩ := matches_peer_spec row net sp dp
          simp only [hm, bind_ok]
          · cases m with
            | Connection => rfl
            | Listener =>
              by_cases hl : listener = count <;>
                simp only [hl, ↓reduceIte, hat1, bind_ok] <;> exact ih _ at1 (by omega)
            | No => simp only [hat1, bind_ok]; exact ih listener at1 (by omega)
    · simp only [hlt, ↓reduceIte]

/-- Hosts whose rows read the same, with the same count, select the same row. -/
theorem find_for_congr {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem s' net sp dp = Tcp.find_for mem s net sp dp := by
  unfold Tcp.find_for
  obtain ⟨n, hn⟩ := hcnt
  rw [hcount, hn, bind_ok, bind_ok]
  exact find_for_loop_congr hRows hrow net sp dp n n.val n 0#usize (by omega)

end TcpLayerTopHandshakeSpecs

#print axioms TcpLayerTopHandshakeSpecs.find_for_congr
