import FictionetLayerTcp.Groups.flight_Flight_replace_groups
import Library
import FictionetLayerTcp.Groups.flight_Flight_repaired
import FictionetLayerTcp.Groups.flight_Flight_replace_packet

/-! # `Flight::repaired`, the one place proofs read it

Advances `retry_at` to `end`, optionally updates `pending_packet_end` and
splits the repaired packet via `replace_packet`, then cancels the retry if
`oversized` finds no remaining oversized packet past `end`.

`flight_repaired_effect` states a run as `RepairedRun`. This is the only file
that unfolds `flight.Flight.repaired`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The middle update step of `Flight::repaired` after finding `offset`. -/
inductive RepairedUpdate {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una start «end» : U64) (offset : Usize) :
    flight.Flight E → Prop
  /-- `offset ≥ self.len`: only `retry_at := end`. -/
  | past_end (ge : ¬ offset < self.len) :
      RepairedUpdate eR eM self una start «end» offset { self with retry_at := «end» }
  /-- Found group, but `start..end` does not lie within `packet`. -/
  | outside_packet {group : flight.PacketRun} {packet : assemble.Run}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM { self with retry_at := «end» } offset = ok group)
      (packet_ok : flight.PacketRun.packet group start = ok packet)
      (outside : ¬ (packet.start ≤ start ∧ «end» ≤ packet.end)) :
      RepairedUpdate eR eM self una start «end» offset { self with retry_at := «end» }
  /-- Within `packet`, full (`start ≤ packet.start`, `¬ end < packet.end`), and `> SMALLEST_MSS`. -/
  | keep_groups {group : flight.PacketRun} {packet : assemble.Run} {diff min_mss : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM { self with retry_at := «end» } offset = ok group)
      (packet_ok : flight.PacketRun.packet group start = ok packet)
      (in_start : packet.start ≤ start)
      (in_end : «end» ≤ packet.end)
      (not_shifted : ¬ start > packet.start)
      (full_end : ¬ «end» < packet.end)
      (sub_ok : «end» - start = ok diff)
      (min_ok : flight.SMALLEST_MSS = ok min_mss)
      (not_small : ¬ diff ≤ min_mss) :
      RepairedUpdate eR eM self una start «end» offset
        { self with
          retry_at := «end»,
          pending_packet_end := if «end» = packet.end then 0#u64 else packet.end }
  /-- Within `packet`, shifted (`start > packet.start`). -/
  | replace_shifted {group : flight.PacketRun} {packet : assemble.Run} {self1 : flight.Flight E}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM { self with retry_at := «end» } offset = ok group)
      (packet_ok : flight.PacketRun.packet group start = ok packet)
      (in_start : packet.start ≤ start)
      (in_end : «end» ≤ packet.end)
      (shifted : start > packet.start)
      (replace_ok : flight.Flight.replace_packet eR eM
        { self with
          retry_at := «end»,
          pending_packet_end := if «end» = packet.end then 0#u64 else packet.end }
        offset group packet { start := start, «end» := «end» } una = ok self1) :
      RepairedUpdate eR eM self una start «end» offset self1
  /-- Within `packet`, aligned (`¬ start > packet.start`), and partial (`end < packet.end`). -/
  | replace_partial {group : flight.PacketRun} {packet : assemble.Run}
      {self1 : flight.Flight E}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM { self with retry_at := «end» } offset = ok group)
      (packet_ok : flight.PacketRun.packet group start = ok packet)
      (in_start : packet.start ≤ start)
      (in_end : «end» ≤ packet.end)
      (not_shifted : ¬ start > packet.start)
      (partial_end : «end» < packet.end)
      (replace_ok : flight.Flight.replace_packet eR eM
        { self with
          retry_at := «end»,
          pending_packet_end := if «end» = packet.end then 0#u64 else packet.end }
        offset group packet { start := start, «end» := «end» } una = ok self1) :
      RepairedUpdate eR eM self una start «end» offset self1
  /-- Within `packet`, aligned (`¬ start > packet.start`), full (`¬ end < packet.end`), and `≤ SMALLEST_MSS`. -/
  | replace_small {group : flight.PacketRun} {packet : assemble.Run}
      {diff min_mss : U64} {self1 : flight.Flight E}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM { self with retry_at := «end» } offset = ok group)
      (packet_ok : flight.PacketRun.packet group start = ok packet)
      (in_start : packet.start ≤ start)
      (in_end : «end» ≤ packet.end)
      (not_shifted : ¬ start > packet.start)
      (full_end : ¬ «end» < packet.end)
      (sub_ok : «end» - start = ok diff)
      (min_ok : flight.SMALLEST_MSS = ok min_mss)
      (small : diff ≤ min_mss)
      (replace_ok : flight.Flight.replace_packet eR eM
        { self with
          retry_at := «end»,
          pending_packet_end := if «end» = packet.end then 0#u64 else packet.end }
        offset group packet { start := start, «end» := «end» } una = ok self1) :
      RepairedUpdate eR eM self una start «end» offset self1

/-- What a run of `Flight::repaired` answers. -/
inductive RepairedRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una start «end» mss : U64) : flight.Flight E → Prop
  /-- No remaining oversized packet past `end`: cancels retry. -/
  | done {offset : Usize} {self1 out : flight.Flight E}
      (first_ok : flight.Flight.first_after eR eM { self with retry_at := «end» } start = ok offset)
      (update : RepairedUpdate eR eM self una start «end» offset self1)
      (no_fin : self1.retry_fin = false)
      (oversized_none : flight.Flight.oversized eR eM self1 «end» una mss = ok none)
      (cancel_ok : flight.Flight.cancel_retry self1 = ok out) :
      RepairedRun eR eM self una start «end» mss out
  /-- Another oversized packet remains past `end`: keeps retry active. -/
  | more {offset : Usize} {self1 : flight.Flight E} {pkt : assemble.Run}
      (first_ok : flight.Flight.first_after eR eM { self with retry_at := «end» } start = ok offset)
      (update : RepairedUpdate eR eM self una start «end» offset self1)
      (no_fin : self1.retry_fin = false)
      (oversized_some : flight.Flight.oversized eR eM self1 «end» una mss = ok (some pkt)) :
      RepairedRun eR eM self una start «end» mss self1
  /-- The pending FIN keeps the retry active, without a data query. -/
  | fin {offset : Usize} {self1 : flight.Flight E}
      (first_ok : flight.Flight.first_after eR eM { self with retry_at := «end» } start = ok offset)
      (update : RepairedUpdate eR eM self una start «end» offset self1)
      (fin_pending : self1.retry_fin = true) :
      RepairedRun eR eM self una start «end» mss self1

/-- The effect lemma of `Flight::repaired`, the only proof that unfolds it. -/
theorem flight_repaired_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una start «end» mss : U64) (out : flight.Flight E) :
    flight.Flight.repaired eR eM self una start «end» mss = ok out ↔
      RepairedRun eR eM self una start «end» mss out := by
  constructor
  · intro h
    unfold flight.Flight.repaired at h
    obtain ⟨offset, hfirst, h⟩ := Library.bind_ok_inv h
    obtain ⟨self1, hupd, h⟩ := Library.bind_ok_inv h
    have hUpdate : RepairedUpdate eR eM self una start «end» offset self1 := by
      by_cases hlt : offset < self.len
      · simp only [hlt, ↓reduceIte] at hupd
        obtain ⟨group, hgrp, hupd⟩ := Library.bind_ok_inv hupd
        obtain ⟨packet, hpkt, hupd⟩ := Library.bind_ok_inv hupd
        by_cases hps : packet.start ≤ start
        · simp only [hps, ↓reduceIte] at hupd
          by_cases hpe : «end» ≤ packet.end
          · simp only [hpe, ↓reduceIte] at hupd
            obtain ⟨pend, hpend, hupd⟩ := Library.bind_ok_inv hupd
            have hpendEq : pend = if «end» = packet.end then 0#u64 else packet.end := by
              by_cases heq : «end» = packet.end
              · simp only [heq, ↓reduceIte] at hpend ⊢
                exact (Library.ok_inj hpend).symm
              · simp only [heq, ↓reduceIte] at hpend ⊢
                exact (Library.ok_inj hpend).symm
            subst hpendEq
            by_cases hsh : start > packet.start
            · simp only [hsh, ↓reduceIte] at hupd
              exact .replace_shifted hlt hgrp hpkt hps hpe hsh hupd
            · simp only [hsh, ↓reduceIte] at hupd
              by_cases hltp : «end» < packet.end
              · simp only [hltp, ↓reduceIte] at hupd
                exact .replace_partial hlt hgrp hpkt hps hpe hsh hltp hupd
              · simp only [hltp, ↓reduceIte] at hupd
                obtain ⟨diff, hsub, hupd⟩ := Library.bind_ok_inv hupd
                obtain ⟨mm, hmin, hupd⟩ := Library.bind_ok_inv hupd
                by_cases hsm : diff ≤ mm
                · simp only [hsm, ↓reduceIte] at hupd
                  exact .replace_small hlt hgrp hpkt hps hpe hsh hltp hsub hmin hsm hupd
                · simp only [hsm, ↓reduceIte] at hupd
                  cases Library.ok_inj hupd
                  exact .keep_groups hlt hgrp hpkt hps hpe hsh hltp hsub hmin hsm
          · simp only [hpe, ↓reduceIte] at hupd
            cases Library.ok_inj hupd
            exact .outside_packet hlt hgrp hpkt (fun ⟨_, h2⟩ => hpe h2)
        · simp only [hps, ↓reduceIte] at hupd
          cases Library.ok_inj hupd
          exact .outside_packet hlt hgrp hpkt (fun ⟨h1, _⟩ => hps h1)
      · simp only [hlt, ↓reduceIte] at hupd
        cases Library.ok_inj hupd
        exact .past_end hlt
    cases fin : self1.retry_fin with
    | false =>
      simp only [fin, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o, hover, h⟩ := Library.bind_ok_inv h
      cases o with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at h
        exact .done hfirst hUpdate fin hover h
      | some pkt =>
        simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .more hfirst hUpdate fin hover
    | true =>
      simp only [fin, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .fin hfirst hUpdate fin
  · intro run
    unfold flight.Flight.repaired
    have evalUpd : ∀ {offset self1}, RepairedUpdate eR eM self una start «end» offset self1 →
        (if offset < self.len then do
          let group ← flight.Flight.group eR eM { self with retry_at := «end» } offset
          let packet ← flight.PacketRun.packet group start
          if packet.start ≤ start then
            if «end» ≤ packet.end then
              let i ← if «end» = packet.end then ok 0#u64 else ok packet.end
              if start > packet.start then
                flight.Flight.replace_packet eR eM
                  { self with retry_at := «end», pending_packet_end := i }
                  offset group packet { start := start, «end» := «end» } una
              else
                if «end» < packet.end then
                  flight.Flight.replace_packet eR eM
                    { self with retry_at := «end», pending_packet_end := i }
                    offset group packet { start := start, «end» := «end» } una
                else
                  let i1 ← «end» - start
                  let i2 ← flight.SMALLEST_MSS
                  if i1 ≤ i2 then
                    flight.Flight.replace_packet eR eM
                      { self with retry_at := «end», pending_packet_end := i }
                      offset group packet { start := start, «end» := «end» } una
                  else ok { self with retry_at := «end», pending_packet_end := i }
            else ok { self with retry_at := «end» }
          else ok { self with retry_at := «end» }
        else ok { self with retry_at := «end» }) = ok self1 := by
      intro offset self1 hu
      have hite : ∀ (pe : U64),
          (if «end» = pe then ok 0#u64 else ok pe) =
            ok (if «end» = pe then 0#u64 else pe) := by
        intro pe; split <;> rfl
      match hu with
      | .past_end (ge := hge) => simp only [hge, ↓reduceIte]
      | .outside_packet (packet := packet) (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (outside := hout) =>
        simp only [hlt, ↓reduceIte, hgrp, bind_ok, hpkt]
        by_cases hps : packet.start ≤ start
        · have hpe : ¬ «end» ≤ packet.end := fun h => hout ⟨hps, h⟩
          simp only [hps, hpe, ↓reduceIte]
        · simp only [hps, ↓reduceIte]
      | .keep_groups (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt)
          (in_start := hps) (in_end := hpe) (not_shifted := hsh) (full_end := hltp)
          (sub_ok := hsub) (min_ok := hmin) (not_small := hnsm) =>
        rw [ite_eq_left hlt, hgrp, bind_ok, hpkt, bind_ok, ite_eq_left hps, ite_eq_left hpe, hite, bind_ok,
          ite_eq_right hsh, ite_eq_right hltp, hsub, bind_ok, hmin, bind_ok, ite_eq_right hnsm]
      | .replace_shifted (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt)
          (in_start := hps) (in_end := hpe) (shifted := hsh) (replace_ok := hrep) =>
        rw [ite_eq_left hlt, hgrp, bind_ok, hpkt, bind_ok, ite_eq_left hps, ite_eq_left hpe, hite, bind_ok,
          ite_eq_left hsh]
        exact hrep
      | .replace_partial (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt)
          (in_start := hps) (in_end := hpe) (not_shifted := hsh)
          (partial_end := hltp) (replace_ok := hrep) =>
        rw [ite_eq_left hlt, hgrp, bind_ok, hpkt, bind_ok, ite_eq_left hps, ite_eq_left hpe, hite, bind_ok,
          ite_eq_right hsh, ite_eq_left hltp]
        exact hrep
      | .replace_small (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt)
          (in_start := hps) (in_end := hpe) (not_shifted := hsh)
          (full_end := hltp) (sub_ok := hsub) (min_ok := hmin) (small := hsm)
          (replace_ok := hrep) =>
        rw [ite_eq_left hlt, hgrp, bind_ok, hpkt, bind_ok, ite_eq_left hps, ite_eq_left hpe, hite, bind_ok,
          ite_eq_right hsh, ite_eq_right hltp, hsub, bind_ok, hmin, bind_ok, ite_eq_left hsm]
        exact hrep
    match run with
    | .done (first_ok := hfirst) (update := hu) (no_fin := fin) (oversized_none := hover)
        (cancel_ok := hcan) =>
      rw [hfirst, bind_ok, evalUpd hu, bind_ok]
      simp only [fin, Bool.false_eq_true, ↓reduceIte, hover, bind_ok, core.option.Option.is_none,
        Option.isNone, hcan]
    | .more (first_ok := hfirst) (update := hu) (no_fin := fin) (oversized_some := hover) =>
      rw [hfirst, bind_ok, evalUpd hu, bind_ok]
      simp only [fin, Bool.false_eq_true, ↓reduceIte, hover, bind_ok, core.option.Option.is_none,
        Option.isNone]
    | .fin (first_ok := hfirst) (update := hu) (fin_pending := fin) =>
      rw [hfirst, bind_ok, evalUpd hu, bind_ok]
      simp only [fin, ↓reduceIte]

end TcpEffect
