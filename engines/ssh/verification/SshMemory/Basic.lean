import SshEngineSpec

/-! Field facts for the helpers every engine step is built from. Spec only:
no translation is imported. -/

namespace SshSpec.Memory

open Ssh SshSpec

/-! ## Disconnect, stop and emit -/

@[simp] theorem stop_closed (s : State) (r : UInt32) : (stop s r).closed = true := rfl
@[simp] theorem stop_inbox (s : State) (r : UInt32) : (stop s r).inbox = [] := rfl
@[simp] theorem stop_ready (s : State) (r : UInt32) : (stop s r).ready = [] := rfl
@[simp] theorem stop_transportReady (s : State) (r : UInt32) : (stop s r).transportReady = [] := rfl
@[simp] theorem stop_output (s : State) (r : UInt32) : (stop s r).output = s.output ++ [.close] := rfl
@[simp] theorem stop_notices (s : State) (r : UInt32) :
    (stop s r).notices = s.notices ++ [.disconnected r] := rfl
@[simp] theorem stop_channels (s : State) (r : UInt32) : (stop s r).channels = s.channels := rfl
@[simp] theorem stop_openings (s : State) (r : UInt32) : (stop s r).openings = s.openings := rfl
@[simp] theorem stop_globalIn (s : State) (r : UInt32) : (stop s r).globalIn = s.globalIn := rfl
@[simp] theorem stop_globalOut (s : State) (r : UInt32) : (stop s r).globalOut = s.globalOut := rfl
@[simp] theorem stop_requestsIn (s : State) (r : UInt32) : (stop s r).requestsIn = s.requestsIn := rfl
@[simp] theorem stop_exchange (s : State) (r : UInt32) : (stop s r).exchange = s.exchange := rfl
@[simp] theorem stop_auth (s : State) (r : UInt32) : (stop s r).auth = s.auth := rfl

@[simp] theorem emit_closed (s : State) (m : Message) : (emit s m).closed = s.closed := rfl
@[simp] theorem emit_inbox (s : State) (m : Message) : (emit s m).inbox = s.inbox := rfl
@[simp] theorem emit_ready (s : State) (m : Message) : (emit s m).ready = s.ready := rfl
@[simp] theorem emit_transportReady (s : State) (m : Message) :
    (emit s m).transportReady = s.transportReady := rfl
@[simp] theorem emit_output (s : State) (m : Message) :
    (emit s m).output = s.output ++ [.packet ⟨m, s.sendSequence, s.sendEpoch, s.sendMaterial⟩] := rfl
@[simp] theorem emit_notices (s : State) (m : Message) : (emit s m).notices = s.notices := rfl
@[simp] theorem emit_channels (s : State) (m : Message) : (emit s m).channels = s.channels := rfl
@[simp] theorem emit_openings (s : State) (m : Message) : (emit s m).openings = s.openings := rfl
@[simp] theorem emit_globalIn (s : State) (m : Message) : (emit s m).globalIn = s.globalIn := rfl
@[simp] theorem emit_globalOut (s : State) (m : Message) : (emit s m).globalOut = s.globalOut := rfl
@[simp] theorem emit_requestsIn (s : State) (m : Message) : (emit s m).requestsIn = s.requestsIn := rfl
@[simp] theorem emit_exchange (s : State) (m : Message) : (emit s m).exchange = s.exchange := rfl
@[simp] theorem emit_auth (s : State) (m : Message) : (emit s m).auth = s.auth := rfl

@[simp] theorem disconnect_closed (s : State) (r : UInt32) : (disconnect s r).closed = true := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_inbox (s : State) (r : UInt32) : (disconnect s r).inbox = [] := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_ready (s : State) (r : UInt32) : (disconnect s r).ready = [] := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_transportReady (s : State) (r : UInt32) :
    (disconnect s r).transportReady = [] := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_notices (s : State) (r : UInt32) :
    (disconnect s r).notices = s.notices ++ [.disconnected r] := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_channels (s : State) (r : UInt32) :
    (disconnect s r).channels = s.channels := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_openings (s : State) (r : UInt32) :
    (disconnect s r).openings = s.openings := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_globalIn (s : State) (r : UInt32) :
    (disconnect s r).globalIn = s.globalIn := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_globalOut (s : State) (r : UInt32) :
    (disconnect s r).globalOut = s.globalOut := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_requestsIn (s : State) (r : UInt32) :
    (disconnect s r).requestsIn = s.requestsIn := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_exchange (s : State) (r : UInt32) :
    (disconnect s r).exchange = s.exchange := by
  unfold disconnect; split <;> rfl
@[simp] theorem disconnect_auth (s : State) (r : UInt32) : (disconnect s r).auth = s.auth := by
  unfold disconnect; split <;> rfl

/-- A disconnect commits at most the farewell packet and the close. -/
theorem disconnect_output (s : State) (r : UInt32) :
    (disconnect s r).output.length ≤ s.output.length + 2 := by
  unfold disconnect; split <;> simp

/-! ## Exchange bookkeeping and channel replacement -/

@[simp] theorem finishExchange_closed (s : State) : (finishExchange s).closed = s.closed := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_inbox (s : State) : (finishExchange s).inbox = s.inbox := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_ready (s : State) : (finishExchange s).ready = s.ready := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_transportReady (s : State) :
    (finishExchange s).transportReady = s.transportReady := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_output (s : State) : (finishExchange s).output = s.output := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_notices (s : State) : (finishExchange s).notices = s.notices := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_channels (s : State) : (finishExchange s).channels = s.channels := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_openings (s : State) : (finishExchange s).openings = s.openings := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_globalIn (s : State) : (finishExchange s).globalIn = s.globalIn := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_requestsIn (s : State) :
    (finishExchange s).requestsIn = s.requestsIn := by
  unfold finishExchange; repeat' (split <;> try rfl)
@[simp] theorem finishExchange_auth (s : State) : (finishExchange s).auth = s.auth := by
  unfold finishExchange; repeat' (split <;> try rfl)

@[simp] theorem putChannel_closed (s : State) (ch : Channel) :
    (putChannel s ch).closed = s.closed := rfl
@[simp] theorem putChannel_inbox (s : State) (ch : Channel) : (putChannel s ch).inbox = s.inbox := rfl
@[simp] theorem putChannel_ready (s : State) (ch : Channel) : (putChannel s ch).ready = s.ready := rfl
@[simp] theorem putChannel_transportReady (s : State) (ch : Channel) :
    (putChannel s ch).transportReady = s.transportReady := rfl
@[simp] theorem putChannel_output (s : State) (ch : Channel) :
    (putChannel s ch).output = s.output := rfl
@[simp] theorem putChannel_notices (s : State) (ch : Channel) :
    (putChannel s ch).notices = s.notices := rfl
@[simp] theorem putChannel_openings (s : State) (ch : Channel) :
    (putChannel s ch).openings = s.openings := rfl
@[simp] theorem putChannel_globalIn (s : State) (ch : Channel) :
    (putChannel s ch).globalIn = s.globalIn := rfl
@[simp] theorem putChannel_requestsIn (s : State) (ch : Channel) :
    (putChannel s ch).requestsIn = s.requestsIn := rfl
@[simp] theorem putChannel_exchange (s : State) (ch : Channel) :
    (putChannel s ch).exchange = s.exchange := rfl
@[simp] theorem putChannel_auth (s : State) (ch : Channel) : (putChannel s ch).auth = s.auth := rfl
@[simp] theorem putChannel_channels_length (s : State) (ch : Channel) :
    (putChannel s ch).channels.length = s.channels.length := by
  simp [putChannel]

/-- A channel of the state after a replacement is the new value or an old
channel. -/
theorem mem_putChannel {s : State} {ch old : Channel} (h : old ∈ (putChannel s ch).channels) :
    old = ch ∨ old ∈ s.channels := by
  simp only [putChannel, List.mem_map] at h
  obtain ⟨prior, hmem, heq⟩ := h
  split at heq
  · exact Or.inl heq.symm
  · exact Or.inr (heq ▸ hmem)

theorem channel_mem {s : State} {id : UInt32} {ch : Channel} (h : channel s id = some ch) :
    ch ∈ s.channels :=
  List.mem_of_find?_eq_some h

end SshSpec.Memory
