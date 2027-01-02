import TcpProtoSpec.Progress
import TcpProtoSpec.Received
import TcpProtoSpec.SendStream.Part1

/-! # How one event changes the receive windows this side has offered -/

set_option autoImplicit false

namespace TcpProtoSpec

open SendStream

variable {space : Nat} {a : Agreed} {p : List Event} {next : UInt32} {wnd : Nat}

theorem sentAcks_snoc (a : Agreed) (p : List Event) (e : Event) :
    sentAcks a (p ++ [e]) = match e with
      | .sent t => if (t.seg.header.flags.ack && !t.seg.header.flags.rst) = true then
          (sentAcks a p).filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
            if t.seg.isSyn = true then t.seg.header.window.toNat
            else t.seg.header.window.toNat * 2 ^ rcvShiftNow a p)]
        else sentAcks a p
      | .received r => if (peerSyn p).isSome = true then (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt)
        else sentAcks a p
      | _ => sentAcks a p := by
  unfold sentAcks
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl

theorem sentSynWindows_snoc (p : List Event) (e : Event) :
    sentSynWindows (p ++ [e]) = match e with
      | .received r =>
        if (peerSyn p).isSome then (sentSynWindows p).filterMap (remainingWindow r.d.rcvNxt)
        else if (peerSyn (p ++ [e])).isSome then
          (ourSyns p).map fun s => (r.seg.header.seq + 1, s.header.window.toNat)
        else sentSynWindows p
      | _ => sentSynWindows p := by
  unfold sentSynWindows
  rw [Progress.withPrefix_append, List.foldl_append]
  cases e <;> rfl

theorem remainingWindow_le {n : UInt32} {w left : UInt32 × Nat} (is : remainingWindow n w = some left) :
    left.2 ≤ w.2 := by
  unfold remainingWindow at is
  dsimp only at is
  split at is
  · split at is <;> cases is
    exact Nat.sub_le _ _
  · cases is; exact Nat.le_refl _

/-- What is left at `n + k` of a window that begins at `n`. -/
theorem remainingWindow_add (n : UInt32) {k w : Nat} (inside : k < w) (near : k < 2 ^ 31) :
    remainingWindow (n + .ofNat k) (n, w) = some (n + .ofNat k, w - k) := by
  have order := le32_pos n (Nat.zero_le k) near
  have used := sub_pos_le n (Nat.zero_le k) (by omega)
  rw [show n + UInt32.ofNat 0 = n from UInt32.add_zero n] at order used
  simp only [remainingWindow, order, used, Nat.sub_zero, ite_true, inside]

/-- The window of a SYN is at most 65535 octets (RFC 7323 2.2). -/
theorem sentSynWindows_le (p : List Event) : ∀ w ∈ sentSynWindows p, w.2 ≤ 65535 := by
  refine snoc_induct (P := fun p => ∀ w ∈ sentSynWindows p, w.2 ≤ 65535) nofun (fun p e ih w member => ?_) p
  rw [sentSynWindows_snoc] at member
  cases e with
  | received r =>
    dsimp only at member
    split at member
    · obtain ⟨old, there, is⟩ := List.mem_filterMap.mp member
      exact (remainingWindow_le is).trans (ih old there)
    · split at member
      · obtain ⟨s, -, rfl⟩ := List.mem_map.mp member
        exact Nat.le_of_lt_succ s.header.window.toNat_lt
      · exact ih w member
  | _ => exact ih w member

theorem onlySynsSent_snoc (p : List Event) (e : Event) :
    onlySynsSent (p ++ [e]) = match e with
      | .sent t => onlySynsSent p && (t.seg.isSyn || t.seg.header.flags.rst)
      | _ => onlySynsSent p := by
  cases e <;> simp [onlySynsSent, txs, Event.tx?]

/-- A window that fits in less space. -/
theorem RcvWndOffered.within {room : Nat} (offered : RcvWndOffered space a p next wnd) (fits : wnd ≤ room) :
    RcvWndOffered room a p next wnd :=
  offered.imp_right (.imp_left fun few => ⟨few.1, fits⟩)

theorem RcvWndOffered.wider {room : Nat} (offered : RcvWndOffered space a p next wnd) (more : space ≤ room) :
    RcvWndOffered room a p next wnd :=
  offered.imp_right (.imp_left fun few => ⟨few.1, few.2.trans more⟩)

/-- RCV.WND is no wider than the widest of what the rule compares it with. -/
theorem rcvWnd_le {bound : Nat} (held : RcvWndOffered space a p next wnd ∨ RcvWndUnscaled space a p wnd)
    (room : space ≤ bound) (field : 65535 ≤ bound) (acks : ∀ w ∈ sentAcks a p, w.2 ≤ bound) : wnd ≤ bound := by
  rcases held with (zero | ⟨-, le⟩ | ⟨w, there, left, at_, -, le⟩) | ⟨-, le⟩
  · omega
  · exact Nat.le_trans le room
  · refine Nat.le_trans le (Nat.le_trans (remainingWindow_le at_) ?_)
    rcases List.mem_append.mp there with acked | syn
    · exact acks w acked
    · exact Nat.le_trans (sentSynWindows_le p w syn) field
  · omega

/-- Before the peer's SYN nothing but our own SYNs and resets goes (RFC 9293 3.10.7.3). -/
theorem onlySynsSent_of_fresh {net : Network} {cfg : LocalConfig} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (fresh : peerSyn p = none) : onlySynsSent p = true := by
  revert events fresh
  refine snoc_induct (P := fun p => (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → peerSyn p = none → onlySynsSent p = true)
    (fun _ _ => rfl) (fun p e ih events fresh => ?_) p
  have ⟨before, now_⟩ := allOk_snoc events
  have unheard : peerSyn p = none := by
    cases known : peerSyn p with
    | none => rfl
    | some s => rw [Handshake.peerSyn_append known] at fresh; cases fresh
  rw [onlySynsSent_snoc]
  cases e with
  | sent t =>
    obtain ⟨-, -, -, -, -, -, plain, -⟩ := now_.sent_rules
    have few : (t.seg.isSyn || t.seg.header.flags.rst) = true := by
      cases syn : t.seg.header.flags.syn <;> cases reset : t.seg.header.flags.rst <;> simp [Segment.isSyn, syn]
      simpa [unheard] using synced_peerSyn (plain syn reset).1
    simp [ih before unheard, few]
  | _ => exact ih before unheard

/-- A window of ours that begins at `next`, and holds `wnd` octets. -/
theorem RcvWndOffered.of_window {w : Nat} (there : (next, w) ∈ sentAcks a p ++ sentSynWindows p) (le : wnd ≤ w) :
    RcvWndOffered space a p next wnd := by
  rcases Nat.eq_zero_or_pos w with zero | open_
  · exact .inl (by omega)
  · have same := remainingWindow_add next (k := 0) open_ (by decide)
    rw [show next + UInt32.ofNat 0 = next from UInt32.add_zero next] at same
    exact .inr (.inr ⟨_, there, _, same, rfl, le⟩)

/-- An arrival at `next`, after the peer's SYN, moves RCV.NXT up by `k` and keeps the right edge. -/
theorem RcvWndOffered.received {r : Rx} (offered : RcvWndOffered space a p next wnd) (syn : (peerSyn p).isSome = true)
    (at_ : r.d.rcvNxt = next) {k : Nat} (le : k ≤ wnd) (near : k < 2 ^ 31) :
    RcvWndOffered space a (p ++ [.received r]) (next + .ofNat k) (wnd - k) := by
  rcases Nat.eq_or_lt_of_le le with all | inside
  · exact .inl (by omega)
  rcases offered with zero | ⟨none_, small⟩ | ⟨w, there, left, is, begins, holds⟩
  · omega
  · exact .inr (.inl ⟨by rw [onlySynsSent_snoc]; exact none_, by omega⟩)
  · refine .inr (.inr ⟨left, ?_, (next + .ofNat k, left.2 - k), ?_, rfl, Nat.sub_le_sub_right holds k⟩)
    · rw [sentAcks_snoc, sentSynWindows_snoc]
      simp only [syn, ite_true, ← List.filterMap_append, at_]
      exact List.mem_filterMap.mpr ⟨w, there, is⟩
    · obtain ⟨n, w⟩ := left
      obtain rfl : n = next := begins
      exact remainingWindow_add n (by omega) near

/-- An entry that is neither sent nor received changes no window offered. -/
theorem RcvWndOffered.quiet {rest : List Event} (offered : RcvWndOffered space a p next wnd)
    (still : ∀ e ∈ rest, e.tx? = none ∧ e.rx? = none) : RcvWndOffered space a (p ++ rest) next wnd := by
  induction rest generalizing p with
  | nil => rwa [List.append_nil]
  | cons e rest ih =>
    rw [List.append_cons]
    refine ih ?_ fun e member => still e (List.mem_cons_of_mem _ member)
    have one := still e List.mem_cons_self
    unfold RcvWndOffered
    rw [sentAcks_snoc, sentSynWindows_snoc, onlySynsSent_snoc]
    cases e <;> first
      | exact offered
      | exact absurd one.1 (Option.some_ne_none _)
      | exact absurd one.2 (Option.some_ne_none _)

/-- Once RCV.NXT has passed `space` octets, the edge of the handshake gives no window again, however long the log goes on. -/
theorem RcvWndUnscaled.used_up {q : List Event} (held : RcvWndUnscaled space a (p ++ q) wnd)
    (used : space ≤ (peerOctets a p).length) : wnd = 0 := by
  have grown := (Received.peerOctets_append a p q).length_le
  have := held.2
  omega

end TcpProtoSpec
