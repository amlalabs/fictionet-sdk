import DhcpEngine.Effect.Returns.Bounds
import DhcpEngine.Effect.Returns.Queue
import DhcpEngine.Effect.Client.ClearOffers
import DhcpEngine.Effect.Client.Emit
import DhcpEngine.Effect.Client.Notice
import DhcpEngine.Effect.Client.Message
import DhcpEngine.Effect.Client.Room
import DhcpEngine.Effect.Client.Push

/-! # Output, room and offer storage with arbitrary caller views -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem output_room_returns (ops : Supplied read cl inst) (s : State) :
    Returns (Client.output_room read cl inst s) := by
  obtain ⟨rows, view⟩ := ops.outputs s.outputs.slots
  simp only [Client.output_room, fictionet_core.queue.Ring.capacity,
    fictionet_core.queue.Ring.impl.len, view, bind_ok]
  split
  · obtain ⟨left, sub, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := rows.len) (y := 6#usize) (by scalar_tac))
    rw [sub, bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem room_returns (ops : Supplied read cl inst) (s : State) :
    Returns (Client.room read cl inst s) := by
  obtain ⟨b, out⟩ := output_room_returns ops s
  obtain ⟨rows, view⟩ := ops.offers s.offers
  simp only [Client.room, out, bind_ok, view]
  split
  · cases s.phase <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem clear_returns (ops : Supplied read cl inst) (h : Bounds c n) :
    Finishes n (Client.clear_offers read cl inst c) := by
  obtain ⟨⟨rows, back⟩, write⟩ := ops.writeOffers c.offers
  obtain ⟨out, loop⟩ := DhcpEngineSend.clear_offers_loop_answers _ rows 0#usize rfl
  simp only [Client.clear_offers, write, bind_ok, uncurry_apply_pair, loop]
  exact ⟨_, rfl, h⟩

theorem output_returns (ops : Supplied read cl inst) (h : Bounds c n) (item : Output B) :
    Finishes n (Client.push read cl inst c item) := by
  obtain ⟨⟨answer, q⟩, run⟩ := push_returns ops.outputs ops.writeOutputs c.outputs item
  refine ⟨{ c with outputs := q }, ?_, h⟩
  exact (push_effect read cl inst c item _).mpr ⟨answer, q, run, rfl⟩

theorem notice_returns (ops : Supplied read cl inst) (h : Bounds c n) (item : Notice B) :
    Finishes n (Client.notice read cl inst c item) := by
  rw [notice_eq]
  exact output_returns ops h _

theorem emit_returns (ops : Supplied read cl inst) (h : Bounds c n) (kind : Kind) :
    Finishes n (Client.emit read cl inst c kind) := by
  have keep : Bounds (emitted c kind) n := by cases kind <;> exact h
  have msg := DhcpEngineSend.message_eq read cl inst c kind
  obtain ⟨last, run, hl⟩ := output_returns ops keep (.Send (DhcpEngineSend.messageOf c kind))
  exact ⟨last, (emit_effect read cl inst c kind last).mpr ⟨_, msg, run⟩, hl⟩

end DhcpReturns
