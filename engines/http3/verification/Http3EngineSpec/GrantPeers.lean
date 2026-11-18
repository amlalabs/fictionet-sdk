import Http3EngineSpec.GrantInput

namespace Http3Engine.Refinement

@[simp] theorem grants_peer_open (c : Config) (state : Connection) (id : Nat) :
    grantView (Http3Engine.peerOpen c state id) = grantView state := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  repeat' first | rfl | simp only [grants_cancel_stream] | split

@[simp] theorem grants_peer_prefix (c : Config) (state : Connection) (id kind : Nat) (stop : Bool) :
    grantView (Http3Engine.peerPrefix c state id kind stop) = grantView state := by
  unfold Http3Engine.peerPrefix
  repeat' first | rfl | split

@[simp] theorem grants_receive_reset (c : Config) (state : Connection) (id : Nat) (error : Error) :
    grantView (Http3Engine.receiveReset c state id error) = grantView state := by
  unfold Http3Engine.receiveReset
  split
  · rfl
  · rename_i row found
    generalize peerCode c row error = code
    repeat' first
      | rfl
      | simp only [grants_cancel_stream]
      | simp only [grants_emit]
      | simp only [grants_abandon]
      | split

@[simp] theorem grants_receive_stop (c : Config) (state : Connection) (id : Nat) (error : Error) :
    grantView (Http3Engine.receiveStop c state id error) = grantView state := by
  unfold Http3Engine.receiveStop
  split
  · rfl
  · rename_i row found
    generalize peerCode c row error = code
    repeat' first
      | rfl
      | simp only [grants_cancel_stream]
      | simp only [grants_reject_push]
      | split

#print axioms grants_peer_open
#print axioms grants_receive_reset
#print axioms grants_receive_stop

end Http3Engine.Refinement
