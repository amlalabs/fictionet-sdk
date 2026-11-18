import H2Controls
import HttpWitness

/-! # The control run's layer paths

Every layer's path on the control history: the link, IPv4 and owned-stream
machines replayed call by call; TCP from the trace's checked host steps;
each HTTP/2 endpoint from the model engine's calls and its obligations; the
routed medium from the translated network implementation. -/

namespace EndToEnd.Http2.Control
open Http.Transport Composition
open Http (Side TcpCall TcpCalled)
open Http.Control (Checked replay replay_path checkLink checkStream)
open Http2Spec.Interface Http2Spec.Interface.Satisfiable

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

noncomputable section

theorem finished : expectedRun.isSome = true := by decide +kernel

def run := expectedRun.get finished
def history := run.2.calls
def records := run.2.persisted

theorem run_eq : expectedRun = some run := (Option.some_get finished).symm

/-! ## Lower layers -/

theorem tcpView_lower (ep : Side) : tcpView ep = lowerObs (Http.tcpObs ep) := by
  funext c
  cases c <;> rfl

private theorem ipPath (ep : Side) : ∃ t, Path (Http.Transport.IpMove ep) IpSpec.RfcExamples.start
    (Http.project (lowered history) (Http.ipObs ep)) t := by
  apply replay_path (checkIp ep)
  cases ep <;> decide +kernel

private theorem linkPath (ep : Side) :
    ∃ t, Path (fun s (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) t =>
      LinkEngineSpec.Transition s p.1 p.2 t) (linkStart ep) (Http.project (lowered history) (Http.linkObs ep)) t := by
  apply replay_path checkLink
  cases ep <;> decide +kernel

private def identifier : Http.Call → Option Nat
  | .stream _ id .. => some id
  | _ => none

private theorem ids : (Http.project (lowered history) identifier).all (· ≤ 1) = true := by decide +kernel

private theorem otherIds {id : Nat} (past : 1 < id) {f : Http.Call → Option α}
    (needs : ∀ c, (f c).isSome → identifier c = some id) : Http.project (lowered history) f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  obtain ⟨e,he,out⟩ := List.mem_filterMap.mp mem
  have used : (f e.call).isSome := by change f e.call = some x at out; simp [out]
  have listed : id ∈ Http.project (lowered history) identifier :=
    List.mem_filterMap.mpr ⟨e, he, needs e.call used⟩
  have small := List.all_eq_true.mp ids id listed
  simp only [decide_eq_true_eq] at small
  omega

theorem streamPath : StreamRun history := by
  intro ep id
  suffices ∃ t, Path (fun x (p : ByteStream.Service.Input × ByteStream.Service.Output) y =>
      ByteStream.Service.call Http.Control.streamCfg x p.1 = (p.2, y)) {}
      (Http.project (lowered history) (Http.streamObs ep id)) t by
    obtain ⟨t, run⟩ := this
    exact ⟨Http.Control.streamCfg, t, by unfold ByteStream.Ownership.Limits.Valid; decide,
      by unfold ByteStream.Ownership.Limits.Valid; decide, run⟩
  apply replay_path checkStream
  match id with
  | 0 | 1 => cases ep <;> decide +kernel
  | n+2 =>
    rw [otherIds (id := n+2) (by omega)]
    · rfl
    · intro c found
      cases c <;> simp [Http.streamObs, identifier] at found ⊢
      exact found.2

/-! ## The HTTP/2 endpoints -/

theorem start_socket (ep : Side) :
    socketAt model (start ep) none = Socket.start (config ep) (start ep).view := by
  obtain ⟨dec, enc⟩ := model_obligations.contexts (config ep) (start ep) (start_made ep)
  unfold socketAt Socket.start
  rw [dec, enc]
  rfl

theorem start_view (ep : Side) : (config ep).start = some (start ep).view := by
  have := model_obligations.start (config ep)
  rw [start_made] at this
  exact this.symm

/-- The control's lower-layer paths at one endpoint, with the endpoint's
HTTP/2 spec moves (which `Fifo.coupled` supplies, under the codec laws). -/
theorem endpoints_of (ep : Side)
    (moves : ∃ s₀, (config ep).start = some s₀ ∧ ∀ id, ∃ t,
      Path (H2Move (config ep)) (Socket.start (config ep) s₀) (project history (h2Obs ep id)) t) :
    EndpointRun ep (Http.ipCfg ep) (iss ep) (config ep) history := by
  obtain ⟨l, link⟩ := linkPath ep
  obtain ⟨i, ip⟩ := ipPath ep
  refine ⟨⟨_, l, link_initial ep, link⟩, ⟨_, i, ip_initial ep, ip⟩,
    ⟨host ep, run.2.hosts ep, ⟨rfl,rfl,rfl,rfl,rfl,source_sound ep,.inl rfl⟩, ?_⟩, moves⟩
  rw [← project_lowered, ← tcpView_lower]
  exact run.2.valid ep

/-! ## The medium -/

private def netFits : NetworkSpec.Action → Bool
  | .step t _ bs => t < NetworkSpec.Limit && bs.all (fun b => b.length < 2^32)
  | _ => true

theorem routed : ∃ m, NetworkSpec.Execution NetRefines.translated medium m
    (networkCalls (edgeHistory history)) := by
  let events := project history (lowerObs Http.netObs)
  let acts := events.map NetworkSpec.VisibleEntry.action
  have fits : acts.all netFits = true := by decide +kernel
  have run := translated_calls acts (by
    intro t p bs member
    have bound := List.all_eq_true.mp fits _ member
    simpa [netFits, List.all_eq_true] using bound)
  rw [edge_projections]
  have eq : (evaluateCalls (NetworkSpec.initial medium) acts).map NetworkSpec.Entry.erase = events := by
    decide +kernel
  change ∃ m, NetworkSpec.Execution NetRefines.translated medium m events
  rw [← eq]
  exact run

/-! ## Time, the log and the milestones -/

private instance (v : ClockView) (e : Event) : Decidable (v.permits e) := by
  unfold ClockView.permits
  split <;> infer_instance

private def checkTime (v : ClockView) : List Event → Bool
  | [] => true
  | e :: rest => decide (v.permits e) && checkTime (v.after e) rest

private theorem checkTime_sound {h : List Event} {v : ClockView} (ok : checkTime v h = true) :
    Timely v h := by
  induction h generalizing v with
  | nil => trivial
  | cons e rest ih =>
    have both := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true both.1, ih both.2⟩

theorem clocked : Timely {} history := checkTime_sound (by decide +kernel)

theorem exact_log : records = history.flatMap capture := by decide +kernel

private inductive Key where
  | ingress (frames : List Bytes)
  | stream (ep : Side) (id : Nat) (i : ByteStream.Service.Input) (o : ByteStream.Service.Output)
  | h2 (ep : Side) (id : Nat) (c : H2Call)
  deriving DecidableEq

private def Key.call : Key → Call
  | .ingress bs => .ingress bs
  | .stream ep n i o => .stream ep n i o
  | .h2 ep n c => .h2 ep n c

private def key (c : Call) : Option {k : Key // k.call = c} := match c with
  | .ingress bs => some ⟨.ingress bs, rfl⟩
  | .stream ep n i o => some ⟨.stream ep n i o, rfl⟩
  | .h2 ep n x => some ⟨.h2 ep n x, rfl⟩
  | _ => none

private def same (a b : Call) : Bool := match key a, key b with
  | some x, some y => decide (x.val = y.val)
  | _, _ => false

private theorem same_call {a b : Call} (eq : same a b = true) : a = b := by
  unfold same at eq
  split at eq
  · rename_i x y _ _
    exact x.property.symm.trans ((congrArg Key.call (of_decide_eq_true eq)).trans y.property)
  · contradiction

/-- Compare decidable milestones in order, skipping every other call. -/
def ordered : List Call → List Call → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: rest, b :: bs => if same a b then ordered rest bs else ordered (a :: rest) bs

theorem ordered_sound {need seen} (ok : ordered need seen = true) : need.Sublist seen := by
  induction seen generalizing need with
  | nil => cases need <;> simp_all [ordered]
  | cons b bs ih =>
    cases need with
    | nil => exact List.nil_sublist _
    | cons a rest =>
      simp only [ordered] at ok
      split at ok
      · rename_i eq
        obtain rfl := same_call eq
        exact .cons_cons _ (ih ok)
      · exact .cons _ (ih ok)

theorem malformed_settings : MalformedSettings malformed :=
  ⟨⟨7, 4, 0, false, 0⟩, [0, 3, 0, 0, 0, 0, 0], by decide, rfl, rfl, by decide, by decide⟩

theorem controls : Controls history :=
  ⟨by decide +kernel, by decide +kernel, malformed_settings, ordered_sound (by decide +kernel)⟩

/-- RFC 7541 §2.2, RFC 9113 §4.3: at the end of the run, on both connections,
each endpoint's encoding context equals its peer's decoding context. -/
theorem hpack_agree : ∀ id ∈ [0, 1],
    (run.2.apps .agent id).enc = (run.2.apps .server id).dec ∧
    (run.2.apps .server id).enc = (run.2.apps .agent id).dec := by decide +kernel

end

end EndToEnd.Http2.Control
