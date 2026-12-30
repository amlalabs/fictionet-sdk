import Http1Engine.Lemmas.OverPipe.Joint
import Http1Engine.Top.Returns

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}

def Connected (p : pipe.Pipe N) : Prop :=
  ∃ start log, pipe.Pipe.new N = ok start ∧
    Streams.Reached (inPlace N) (calls N) side Ends start p log

theorem Connected.inv {p : pipe.Pipe N} (h : Connected p) : ∃ log, Inv p log := by
  obtain ⟨start, log, made, past⟩ := h
  exact ⟨log, inv_reached made past⟩

variable {p : pipe.Pipe N} {log : List (Machines.Streams.Side × Machines.Streams.Op)}

theorem pipe_call (valid : Inv p log) (t : fictionet_core.Time) (e : pipe.End) (c : Call Unit) :
    Returns ((calls N).call p t e c) := by
  rcases valid.2 with gone | ⟨live, dir⟩
  · exact ⟨_, call_gone _ gone t e c⟩
  suffices ∃ o q, pipe.Pipe.serve p e c = ok (o, q) by
    obtain ⟨o, q, served⟩ := this
    exact ⟨_, call_eq p live t e c o q served⟩
  cases c with
  | Receive n =>
    obtain ⟨_, _, ran, _⟩ := ring_receive _ (dir (flip e)).wf n
    exact ⟨_, _, serve_receive p e n _ _ ran⟩
  | Send n u =>
    obtain ⟨_, _, ran, _⟩ := ring_send _ (dir e).wf n
    exact ⟨_, _, serve_send p e n u _ _ ran⟩
  | Close =>
    obtain ⟨_, _, ran, _⟩ := ring_close (ring p e)
    exact ⟨_, _, serve_close p e _ _ ran⟩
  | Abort =>
    obtain ⟨_, ran, _⟩ := serve_abort p e
    exact ⟨_, _, ran⟩

theorem pipe_write (valid : Inv p log) (e : pipe.End) :
    Returns ((inPlace N).writable_front_mut p e) := by
  rcases valid.2 with gone | ⟨live, dir⟩
  · exact ⟨_, writable_gone p gone e⟩
  obtain ⟨_, _, ran, _⟩ := ring_writable _ (dir e).wf
  exact ⟨_, writable_eq p live e _ _ ran⟩

theorem pipe_status (valid : Inv p log) (e : pipe.End) :
    Returns ((inPlace N).status p e) := by
  rcases valid.2 with gone | ⟨live, _⟩
  · exact ⟨_, status_gone p gone e⟩
  change Returns (pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status p e)
  unfold pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status pipe.Pipe.aborted pipe.Pipe.info
  rw [live]
  cases hw : (ring p (flip e)).writing <;>
    simp [Returns, incoming_eq, outgoing_eq, index_ring, hw, lift]

theorem pipe_read (valid : Inv p log) (e : pipe.End) :
    ∃ a b, (inPlace N).readable p e = ok (a,b) ∧ Returns (a.len + b.len) := by
  rcases valid.2 with gone | ⟨live, dir⟩
  · change ∃ a b, pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable p e =
      ok (a,b) ∧ Returns (a.len + b.len)
    unfold pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipe.Pipe.aborted
    have index : Std.Array.index_usize p.rings 0#usize = ok (ring p .A) := index_ring p .A
    obtain ⟨s, take, len⟩ := range_to_index (ring p .A).octets 0#usize (by simp)
    simp only [gone, bind_ok, ↓reduceIte, index, take]
    have size : s.len = 0#usize := UScalar.eq_of_val_eq (by simp [len])
    refine ⟨s, s, rfl, ?_⟩
    rw [size]; exact ⟨0#usize, Streams.Over.uadd_eq (by simp)⟩
  have wf := (dir (flip e)).wf
  obtain ⟨a,b, read, content⟩ := ring_readable _ wf
  have sum : a.len.val + b.len.val ≤ N.val := by
    rw [Slice.len_val, Slice.len_val, ← List.length_append, content, content_length _ wf]
    exact wf.1
  obtain ⟨total, add, _⟩ := add_ok _ _ sum
  rw [readable_eq p live e]
  have added : Returns (a.len + b.len) := ⟨total, add⟩
  exact ⟨a,b,read,added⟩

end Http1EngineOverPipe
