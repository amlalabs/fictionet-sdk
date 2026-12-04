import DnsEngine.Lemmas.Resolver.TickHelpers

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Usize}

/-! ## A reply -/

/-- `replied` writes only a row's `server_next`. -/
theorem replied_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (reply.Dns.replied s slot server) (Inv cfg d) := by
  intro s' h'
  unfold reply.Dns.replied at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, back, hmut, _hr19⟩ := h'; obtain ⟨a, -, rfl⟩ := _hr19
    obtain ⟨hs, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hs) ⟨rfl, rfl, rfl⟩
      (SameCount.refl' rfl rfl rfl rfl rfl)
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem restart_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.restart s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, _hr18⟩ := h'; obtain ⟨back, hmut, rfl⟩ := _hr18
  have hi1 := clear_queries_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ {
    sent := rfl,
    sent_count := rfl,
    udp_sends := rfl,
    tcp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem retry_classic_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_classic s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.retry_classic at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, _hr17⟩ := h'; obtain ⟨back, hmut, h'⟩ := _hr17
  have hi1 := restart_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine spend_inv _ slot ?_ s' h'
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ {
    sent := rfl,
    sent_count := rfl,
    udp_sends := rfl,
    tcp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem retry_tcp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_tcp s slot server) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.retry_tcp at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, _hr15⟩ := h'; obtain ⟨back, hmut, i, _hr16⟩ := _hr15; obtain ⟨-, h'⟩ := _hr16
  obtain ⟨o, -, h'⟩ := h'
  have hi1 := restart_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine spend_inv _ slot ?_ s' h'
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ {
    sent := rfl,
    sent_count := rfl,
    udp_sends := rfl,
    tcp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem leave_round_same (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameKey p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, _, i, _hr14⟩ := h; obtain ⟨-, rfl⟩ := _hr14
    exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem leave_round_count (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameCount p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, _, i, _hr13⟩ := h; obtain ⟨-, rfl⟩ := _hr13
    exact {
      sent := rfl,
      sent_count := rfl,
      udp_sends := rfl,
      tcp_sends := rfl,
      remaining_le := Nat.le_refl _ }
  · rw [ok_eq_ok] at h; subst h; exact {
    sent := rfl,
    sent_count := rfl,
    udp_sends := rfl,
    tcp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem remove_server_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.remove_server s at_ slot server) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.remove_server at h'
  ok_simp h'
  obtain ⟨p, _, b, _hr12⟩ := h'; obtain ⟨-, h'⟩ := _hr12
  split at h'
  · ok_simp h'
    obtain ⟨tried, _, row, _hr8⟩ := h'; obtain ⟨back, hmut, i, _hr9⟩ := _hr8
    obtain ⟨_, i1, _, _hr10⟩ := _hr9; obtain ⟨row1, hrow1, row2, _hr11⟩ := _hr10
    obtain ⟨hrow2, h'⟩ := _hr11
    obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    have hk1 := leave_round_same _ server row1 hrow1
    have hc1 := leave_round_count _ server row1 hrow1
    have hk2 : SameKey row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨rfl, rfl, rfl⟩)
    have hc2 : SameCount row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact {
        sent := rfl, sent_count := rfl, udp_sends := rfl, tcp_sends := rfl,
        remaining_le := Nat.le_refl _ })
    refine spend_inv _ slot ?_ s' h'
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hsl)
      ((SameKey.trans ⟨rfl, rfl, rfl⟩ hk1).trans (hk2.trans ⟨rfl, rfl, rfl⟩))
      (by
        refine SameCount.trans ?_ (hc1.trans (hc2.trans ?_))
        · exact { sent := rfl, sent_count := rfl, udp_sends := rfl, tcp_sends := rfl,
                  remaining_le := Nat.le_refl _ }
        · exact { sent := rfl, sent_count := rfl, udp_sends := rfl, tcp_sends := rfl,
                  remaining_le := Nat.le_refl _ })
  · exact finish_inv s at_ _ h no_servers_ok s' h'

theorem consume_attempt_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (id : U16) (h : Inv cfg d s) :
    Ok (retry.Dns.consume_attempt s slot route id) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.consume_attempt at h'
  ok_simp h'
  obtain ⟨row, back, hmut, _hr7⟩ := h'; obtain ⟨i, a, -, rfl⟩ := _hr7
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine h.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get h.rows slot hsl) ⟨rfl, rfl, rfl⟩ { sent := rfl, sent_count := rfl, udp_sends := rfl, tcp_sends := rfl, remaining_le := Nat.le_refl _ }

theorem server_fault_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16)
    (h : Inv cfg d s) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.server_fault at h'
  ok_simp h'
  obtain ⟨s1, hs1, h'⟩ := h'
  have hi1 := remove_server_inv s at_ slot server h s1 hs1
  split at h'
  · exact consume_attempt_inv s1 slot route id hi1 s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact hi1

theorem record_rtt_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (h : Inv cfg d s) :
    Ok (rtt.Dns.record_rtt s slot route) (Inv cfg d) := by
  intro s' h'
  unfold rtt.Dns.record_rtt at h'
  split at h'
  · ok_simp h'
    obtain ⟨o, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · unfold rtt.Dns.remember at h'
      ok_simp h'
      obtain ⟨sl, _, sl1, _hr6⟩ := h'; obtain ⟨-, sl2, -, rfl⟩ := _hr6
      exact h.same rfl rfl rfl rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-- `Dns::take_reply` keeps the invariant. -/
theorem take_reply_inv {cfg : Config P X}
    {d : List (U16 × U16)} (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize)
    (route : Route) (msg : message.Message B R) (h : Inv cfg d s) :
    Ok (reply.Dns.take_reply inst s at_ route msg) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold reply.Dns.take_reply at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨slot, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨server, _, p, _hr5⟩ := h'; obtain ⟨-, ha, -, h'⟩ := _hr5
      split at h'
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact finish_inv s at_ _ h truncated_ok s1 hs1
      · unfold reply.Dns.again_over_tcp at h'
        ok_simp h'
        obtain ⟨p1, _, i, _hr4⟩ := h'; obtain ⟨-, h'⟩ := _hr4
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h truncated_ok s1 hs1
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact retry_tcp_inv s slot server h s1 hs1
      · unfold reply.Dns.again_classic at h'
        ok_simp h'
        obtain ⟨p1, _, b, _hr3⟩ := h'; obtain ⟨-, h'⟩ := _hr3
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, s2, _hr2⟩ := h'; obtain ⟨hs2, rfl⟩ := _hr2
          exact replied_inv s1 slot server (retry_classic_inv s slot h s1 hs1) s2 hs2
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h edns_unavailable_ok s1 hs1
      · ok_simp h'
        obtain ⟨i, _, s1, _hr1⟩ := h'; obtain ⟨hs1, h'⟩ := _hr1
        have hi1 := server_fault_inv s at_ slot server route i h s1 hs1
        split at h' <;> (rw [ok_eq_ok] at h'; subst h'; exact hi1)
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact record_rtt_inv s slot route h s1 hs1


end DnsResolverInv
