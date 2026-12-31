import TcpLayer.Effect.Flight.Repaired
import TcpLayer.Effect.Flight.ReplacePacket
import TcpLayer.Effect.Flight.Retransmitted
import TcpLayer.Lemmas.Flight.AlikeReplace
import TcpLayer.Lemmas.Flight.AlikeRetry

/-! # Text that goes again changes alike tables in the same way

A retransmission and a repair for a smaller path put at most four groups more in the table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two one' two' : flight.Flight E} {size size' more : Nat}

/-- A table with a group knows its places. -/
private theorem counted_of_pos {f : flight.Flight E} (cap : FlightCapWf lw f) (some_ : 0 < f.len.val) :
    Counted lw f ∧ f.capacity ≠ 0#usize := by
  obtain ⟨arena, is_some, half, pos, _⟩ := cap.arena_of_pos some_
  exact ⟨by simpa only [Counted, flightPlaces, is_some] using half, fun zero => by rw [zero] at pos; cases pos⟩

private theorem Alike.replace_packet (alike : Alike lw size size' (more + 4) one two) {offset : Usize} (here : offset < one.len)
    {group : flight.PacketRun} {packet repaired : assemble.Run} {una : U64}
    (run : flight.Flight.replace_packet eR eM one offset group packet repaired una = ok one')
    (run' : flight.Flight.replace_packet eR eM two offset group packet repaired una = ok two') : Alike lw size size' more one' two' := by
  have inside : offset.val < one.len.val := here
  obtain ⟨counted, some_place⟩ := counted_of_pos alike.cap (by omega)
  obtain ⟨counted', some_place'⟩ := counted_of_pos alike.cap' (by rw [alike.len]; omega)
  cases (flight_replace_packet_effect ..).mp run with
  | mk kept_ok prefix_step sent_ok pend_ok after_ok replace_ok =>
  cases (flight_replace_packet_effect ..).mp run' with
  | mk kept_ok' prefix_step' sent_ok' pend_ok' after_ok' replace_ok' =>
  cases Library.ok_inj (kept_ok.symm.trans kept_ok')
  cases Library.ok_inj (sent_ok.symm.trans sent_ok')
  cases Library.ok_inj (pend_ok.symm.trans pend_ok')
  cases Library.ok_inj (after_ok.symm.trans after_ok')
  have next := Library.add_val after_ok
  have few : ∀ {parts : List flight.PacketRun}, (nonEmptyParts parts).length ≤ parts.length := List.length_filter_le _ _
  refine alike.replace counted counted' some_place some_place' (by scalar_tac)
    ((Nat.add_le_add_right few _).trans (by simp; scalar_tac)) replace_ok ?_
  convert replace_ok' using 6
  cases prefix_step with
  | some more_ single_ok =>
    cases prefix_step' with
    | some _ single_ok' => exact Library.ok_inj (single_ok.symm.trans single_ok')
    | empty none_ => exact absurd more_ none_
  | empty none_ =>
    cases prefix_step' with
    | some more_ => exact absurd more_ none_
    | empty => rfl

theorem Alike.repaired (alike : Alike lw size size' (more + 4) one two) {una start «end» mss : U64}
    (run : flight.Flight.repaired eR eM one una start «end» mss = ok one')
    (run' : flight.Flight.repaired eR eM two una start «end» mss = ok two') : Alike lw size size' more one' two' := by
  have started : Alike lw size size' (more + 4) { one with retry_at := «end» } { two with retry_at := «end» } :=
    alike.marked rfl (by rw [alike.marks])
  suffices updated : ∀ {offset offset' : Usize} {a b : flight.Flight E},
      flight.Flight.first_after eR eM { one with retry_at := «end» } start = ok offset →
      flight.Flight.first_after eR eM { two with retry_at := «end» } start = ok offset' →
      RepairedUpdate eR eM one una start «end» offset a → RepairedUpdate eR eM two una start «end» offset' b →
      Alike lw size size' more a b by
    cases (flight_repaired_effect ..).mp run with
    | done first_ok update no_fin none_ cancel_ok =>
      cases (flight_repaired_effect ..).mp run' with
      | done first_ok' update' _ _ cancel_ok' => exact (updated first_ok first_ok' update update').cancel cancel_ok cancel_ok'
      | more first_ok' update' _ some_ =>
        cases Library.ok_inj (((updated first_ok first_ok' update update').oversized none_).symm.trans some_)
      | fin first_ok' update' fin => rw [(updated first_ok first_ok' update update').marks, no_fin] at fin; cases fin
    | more first_ok update no_fin some_ =>
      cases (flight_repaired_effect ..).mp run' with
      | done first_ok' update' _ none_ =>
        cases Library.ok_inj (((updated first_ok first_ok' update update').oversized some_).symm.trans none_)
      | more first_ok' update' => exact updated first_ok first_ok' update update'
      | fin first_ok' update' fin => rw [(updated first_ok first_ok' update update').marks, no_fin] at fin; cases fin
    | fin first_ok update fin =>
      cases (flight_repaired_effect ..).mp run' with
      | done first_ok' update' no_fin | more first_ok' update' no_fin =>
        rw [(updated first_ok first_ok' update update').marks, fin] at no_fin; cases no_fin
      | fin first_ok' update' => exact updated first_ok first_ok' update update'
  intro offset offset' a b first_ok first_ok' update update'
  cases Library.ok_inj ((started.first_after first_ok).symm.trans first_ok')
  have len := alike.len
  cases update with
  | past_end ge =>
    cases update' with
    | past_end => exact started.weaken (by omega)
    | outside_packet lt | replaced lt => exact absurd (len ▸ lt) ge
  | outside_packet lt group_ok packet_ok outside =>
    cases update' with
    | past_end ge => exact absurd (len ▸ lt) ge
    | outside_packet => exact started.weaken (by omega)
    | replaced _ group_ok' packet_ok' in_start in_end =>
      cases Library.ok_inj ((started.group lt group_ok).symm.trans group_ok')
      cases Library.ok_inj (packet_ok.symm.trans packet_ok')
      exact absurd ⟨in_start, in_end⟩ outside
  | replaced lt group_ok packet_ok in_start in_end replace_ok =>
    cases update' with
    | past_end ge => exact absurd (len ▸ lt) ge
    | outside_packet _ group_ok' packet_ok' outside =>
      cases Library.ok_inj ((started.group lt group_ok).symm.trans group_ok')
      cases Library.ok_inj (packet_ok.symm.trans packet_ok')
      exact absurd ⟨in_start, in_end⟩ outside
    | replaced _ group_ok' packet_ok' _ _ replace_ok' =>
      cases Library.ok_inj ((started.group lt group_ok).symm.trans group_ok')
      cases Library.ok_inj (packet_ok.symm.trans packet_ok')
      refine Alike.replace_packet (alike.marked ?_ ?_) (by exact lt) replace_ok replace_ok'
      · rfl
      · rw [alike.marks]

/-- What a retransmission keeps of the group it starts in, and of the one it ends in. -/
private theorem Alike.borders (alike : Alike lw size size' more one two) {first last after_ after' : Usize} {start «end» end1 : U64}
    {before before' : flight.PacketRun × flight.PacketRun} {behind behind' : flight.PacketRun × flight.PacketRun}
    (pre : RetransPrefix eR eM one first start before) (pre' : RetransPrefix eR eM two first start before')
    (suf : RetransSuffix eR eM one last «end» end1 (after_, behind))
    (suf' : RetransSuffix eR eM two last «end» end1 (after', behind')) :
    before' = before ∧ after' = after_ ∧ behind' = behind := by
  have len := alike.len
  constructor
  · cases pre with
    | past_end ge =>
      cases pre' with
      | past_end => rfl
      | no_split lt | split lt => exact absurd (len ▸ lt) ge
    | no_split lt group_ok ge_start =>
      cases pre' with
      | past_end | no_split => rfl
      | split _ group_ok' lt_start =>
        cases Library.ok_inj ((alike.group lt group_ok).symm.trans group_ok')
        exact absurd lt_start ge_start
    | split lt group_ok lt_start packet_ok tail_ok =>
      cases pre' with
      | past_end ge => exact absurd (len ▸ lt) ge
      | no_split _ group_ok' ge_start =>
        cases Library.ok_inj ((alike.group lt group_ok).symm.trans group_ok')
        exact absurd lt_start ge_start
      | split _ group_ok' _ packet_ok' tail_ok' =>
        cases Library.ok_inj ((alike.group lt group_ok).symm.trans group_ok')
        cases Library.ok_inj (packet_ok.symm.trans packet_ok')
        cases Library.ok_inj (tail_ok.symm.trans tail_ok')
        rfl
  · cases suf with
    | past_end ge =>
      cases suf' with
      | past_end => exact ⟨rfl, rfl⟩
      | no_split lt | split lt => exact absurd (len ▸ lt) ge
    | no_split lt group_ok ge_end =>
      cases suf' with
      | past_end | no_split => exact ⟨rfl, rfl⟩
      | split _ group_ok' lt_end =>
        cases Library.ok_inj ((alike.group lt group_ok).symm.trans group_ok')
        exact absurd lt_end ge_end
    | split lt group_ok lt_end packet_ok head_ok after_ok =>
      cases suf' with
      | past_end ge => exact absurd (len ▸ lt) ge
      | no_split _ group_ok' ge_end =>
        cases Library.ok_inj ((alike.group lt group_ok).symm.trans group_ok')
        exact absurd lt_end ge_end
      | split _ group_ok' _ packet_ok' head_ok' after_ok' =>
        cases Library.ok_inj ((alike.group lt group_ok).symm.trans group_ok')
        cases Library.ok_inj (packet_ok.symm.trans packet_ok')
        cases Library.ok_inj (head_ok.symm.trans head_ok')
        cases Library.ok_inj (after_ok.symm.trans after_ok')
        exact ⟨rfl, rfl⟩

/-- The parts of a retransmission are at most four more than the groups they replace. -/
private theorem retransmitted_few {f f1 f2 : flight.Flight E} {iss una maxBound textBound : Nat}
    (wf : FlightWf lw f iss una maxBound textBound) {start «end» end1 una_ : U64} {first last after_ : Usize}
    {pref pref_tail sent suff suff_head : flight.PacketRun} (some_ : ¬ «end» ≤ start) (cap_step : EnsureCapacity eR eM f f1)
    (discard_ok : flight.Flight.discard_acked_groups eR eM f1 una_ = ok f2)
    (first_ok : flight.Flight.first_after eR eM f2 start = ok first) (end1_ok : «end» - 1#u64 = ok end1)
    (last_ok : flight.Flight.first_after eR eM f2 end1 = ok last)
    (suffix_step : RetransSuffix eR eM f2 last «end» end1 (after_, suff, suff_head)) :
    after_.val ≤ f2.len.val ∧
      (nonEmptyParts [pref, pref_tail, sent, suff_head, suff]).length + first.val ≤ after_.val + 4 := by
  obtain ⟨_, cap_step', wf1, _⟩ := flight_ensure_capacity_total (eR := eR) (eM := eM) wf
  cases Library.ok_inj (((ensure_flight_capacity_effect ..).mpr cap_step').symm.trans
    ((ensure_flight_capacity_effect ..).mpr cap_step))
  obtain ⟨_, discard_ok', wf2, _⟩ := flight_discard_acked_groups_total wf1 una_
  cases Library.ok_inj (discard_ok'.symm.trans discard_ok)
  obtain ⟨_, first_ok', _, low, _⟩ := flight_first_after_total wf2 start
  cases Library.ok_inj (first_ok'.symm.trans first_ok)
  obtain ⟨_, last_ok', last_le, _, high⟩ := flight_first_after_total wf2 end1
  cases Library.ok_inj (last_ok'.symm.trans last_ok)
  have order : first.val ≤ last.val := by
    by_contra less
    have := low last.val (by omega)
    have := high last.val le_rfl (by scalar_tac)
    have := Library.sub_val end1_ok
    scalar_tac
  have five : (nonEmptyParts [pref, pref_tail, sent, suff_head, suff]).length ≤ 5 := List.length_filter_le _ _
  have none_ : nonEmptyParts [flight.PacketRun.EMPTY, flight.PacketRun.EMPTY] = [] := by
    rw [flight.PacketRun.EMPTY_eq]; rfl
  have three : (nonEmptyParts [pref, pref_tail, sent]).length ≤ 3 := List.length_filter_le _ _
  cases suffix_step with
  | past_end | no_split =>
    refine ⟨last_le, ?_⟩
    rw [show [pref, pref_tail, sent, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY] =
      [pref, pref_tail, sent] ++ [flight.PacketRun.EMPTY, flight.PacketRun.EMPTY] from rfl, nonEmptyParts,
      List.filter_append, ← nonEmptyParts, ← nonEmptyParts, none_, List.append_nil]
    omega
  | split lt _ _ _ _ after_ok =>
    have := Library.add_val after_ok
    constructor <;> scalar_tac

theorem Alike.retransmitted (alike : Alike lw size size' (more + 4) one two) {iss una maxBound textBound : Nat}
    (wf : FlightWf lw one iss una maxBound textBound) {start «end» una_ : U64}
    (run : flight.Flight.retransmitted eR eM one start «end» una_ = ok one')
    (run' : flight.Flight.retransmitted eR eM two start «end» una_ = ok two') : Alike lw size size' more one' two' := by
  cases (flight_retransmitted_effect ..).mp run with
  | empty le =>
    cases (flight_retransmitted_effect ..).mp run' with
    | empty => exact alike.weaken (by omega)
    | zero_cap gt | replaced gt => exact absurd le gt
  | zero_cap gt cap_step cap_zero clear_ok cancel_ok =>
    cases (flight_retransmitted_effect ..).mp run' with
    | empty le => exact absurd le gt
    | zero_cap _ cap_step' _ clear_ok' cancel_ok' =>
      exact (((alike.ensured cap_step cap_step').1.clear_groups clear_ok clear_ok').cancel cancel_ok cancel_ok').weaken (by omega)
    | replaced _ cap_step' cap_pos =>
      obtain ⟨alike, counted, counted'⟩ := alike.ensured cap_step cap_step'
      exact absurd ((alike.no_place counted counted').mp cap_zero) cap_pos
  | replaced gt cap_step cap_pos discard_ok first_ok end1_ok last_ok sent_ok prefix_step suffix_step replace_ok =>
    cases (flight_retransmitted_effect ..).mp run' with
    | empty le => exact absurd le gt
    | zero_cap _ cap_step' cap_zero =>
      obtain ⟨alike, counted, counted'⟩ := alike.ensured cap_step cap_step'
      exact absurd ((alike.no_place counted counted').mpr cap_zero) cap_pos
    | replaced _ cap_step' cap_pos' discard_ok' first_ok' end1_ok' last_ok' sent_ok' prefix_step' suffix_step' replace_ok' =>
      obtain ⟨alike, counted, counted'⟩ := alike.ensured cap_step cap_step'
      have alike := alike.discard discard_ok discard_ok'
      cases Library.ok_inj ((alike.first_after first_ok).symm.trans first_ok')
      cases Library.ok_inj (end1_ok.symm.trans end1_ok')
      cases Library.ok_inj ((alike.first_after last_ok).symm.trans last_ok')
      cases Library.ok_inj (sent_ok.symm.trans sent_ok')
      obtain ⟨before, rfl, behind⟩ := alike.borders prefix_step prefix_step' suffix_step suffix_step'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj before
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj behind
      obtain ⟨inside, few⟩ := retransmitted_few wf gt cap_step discard_ok first_ok end1_ok last_ok suffix_step
      obtain ⟨counted, same⟩ := discard_counted counted discard_ok
      obtain ⟨counted', same'⟩ := discard_counted counted' discard_ok'
      refine Alike.replace (alike.marked ?_ ?_) (by exact counted) (by exact counted') (by exact same ▸ cap_pos)
        (by exact same' ▸ cap_pos') (by exact inside) (by exact few) replace_ok replace_ok'
      · rfl
      · rw [alike.marks]

end TcpLayerFlight
