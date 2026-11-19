import SshRefines.ConnectionMessage
import SshRefines.Service

/-! # One processed service packet (RFC 4253 sections 10-11, RFC 4252 sections 5-6)

`number_spec`: the Rust message number is the spec's `Message.number` of
the view. `active_service_spec`: `active_service` is `SshSpec.activeService`
of the view. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The number of every message is the spec's number of its view. -/
theorem number_spec (m : Model B N M A) (x : types.Msg B N) :
    ∃ n, types.Msg.number x = ok n ∧ n.val = SshSpec.Message.number (msg m x) := by
  cases x <;> refine ⟨_, rfl, ?_⟩ <;>
    simp [msg, SshSpec.Message.number, Ssh.msgNum, Ssh.encodeMsg, types.number.DISCONNECT,
      types.number.IGNORE, types.number.UNIMPLEMENTED, types.number.DEBUG,
      types.number.SERVICE_REQUEST, types.number.SERVICE_ACCEPT, types.number.KEXINIT,
      types.number.NEWKEYS, types.number.KEXDH_INIT, types.number.KEXDH_REPLY,
      types.number.USERAUTH_REQUEST, types.number.USERAUTH_FAILURE,
      types.number.USERAUTH_SUCCESS, types.number.USERAUTH_BANNER, types.number.USERAUTH_60,
      types.number.GLOBAL_REQUEST, types.number.REQUEST_SUCCESS, types.number.REQUEST_FAILURE,
      types.number.CHANNEL_OPEN, types.number.CHANNEL_OPEN_CONFIRMATION,
      types.number.CHANNEL_OPEN_FAILURE, types.number.CHANNEL_WINDOW_ADJUST,
      types.number.CHANNEL_DATA, types.number.CHANNEL_EXTENDED_DATA, types.number.CHANNEL_EOF,
      types.number.CHANNEL_CLOSE, types.number.CHANNEL_REQUEST, types.number.CHANNEL_SUCCESS,
      types.number.CHANNEL_FAILURE]
  all_goals rfl

/-- `active_service` is `SshSpec.activeService` of the view. -/
theorem active_service_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) :
    ∃ o, engine.Ssh.active_service bi wi ai s = ok o ∧
      o.map m.bytes = SshSpec.activeService (view m c s) := by
  have cl := laws.cloneBytes
  unfold engine.Ssh.active_service SshSpec.activeService
  by_cases ha : s.auth.accepted
  · exact ⟨some s.auth.service, by simp [ha, cl], by simp [ha, view, authentication]⟩
  · cases hs : s.service with
    | none => exact ⟨none, by simp [ha], by simp [ha, hs, view, authentication]⟩
    | some x =>
      obtain ⟨sl, hsl, hv⟩ := laws.asRef x
      have : sliceBytes sl = m.bytes x := hv
      by_cases hu : m.bytes x = SshSpec.«name» "ssh-userauth"
      · exact ⟨none, by simp [ha, hsl, is_userauth_spec, this, hu],
          by simp [ha, hs, view, authentication, hu]⟩
      · exact ⟨some x, by simp [ha, hsl, is_userauth_spec, this, hu, cl],
          by simp [ha, hs, view, authentication, hu]⟩

/-- The body of `SshSpec.process` after the two guards, as written there,
on the state with the packet already taken from the inbox. -/
def processArm (c : SshSpec.Config) (s : SshSpec.State) (p : SshSpec.Inbound) : SshSpec.State :=
  let m := p.packet.message
  match m with
  | .unrecognized _ _ =>
      if 80 ≤ m.number && SshSpec.activeService s != some (SshSpec.«name» "ssh-connection") then
        { s with notices := s.notices ++
          [.serviceMessage ((SshSpec.activeService s).getD []) p.packet.payload] }
      else { s with transportReady := s.transportReady ++ [.unimplemented p.sequence] }
  | .serviceRequest n => serviceArm c s n p.serviceAllowed
  | .userauthRequest user service method =>
      if !p.serviceAllowed || s.service != some (SshSpec.«name» "ssh-userauth") then
        SshSpec.disconnect s 2
      else SshSpec.authenticate c s user service method
  | .userauthFailure .. | .userauthSuccess | .userauthBanner .. |
      .userauthPkOk .. | .userauthPasswdChangereq .. =>
      { s with transportReady := s.transportReady ++ [.unimplemented p.sequence] }
  | _ => if !p.serviceAllowed then SshSpec.disconnect s 2
      else if SshSpec.connectionActive s then SshSpec.connectionMessage c s m
      else if 80 ≤ m.number then
        { s with notices := s.notices ++
          [.serviceMessage ((SshSpec.activeService s).getD []) p.packet.payload] }
      else SshSpec.disconnect s 2

/-- Room for one processed packet, each part asked only where the Rust uses
it: output and notices for a disconnect, a notice and a transport entry,
ready room for SERVICE_ACCEPT and the connection layer, the connection
layer's segment and remote-forwarding room only for a packet that reaches
it (service allowed, connection service active), and the authentication
limits of a USERAUTH_REQUEST that is authenticated. -/
structure ProcessRoom (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (p : engine.Inbound B N) : Prop where
  out : (ringList s.output).length + 1 < s.output.slots.val.length
  notices : (ringList s.notices).length + 1 < s.notices.slots.val.length
  batch : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit
  data : p.service_allowed = true → SshSpec.connectionActive (view m c s) = true →
    DataRoom m s p.message
  remote : p.service_allowed = true → SshSpec.connectionActive (view m c s) = true →
    RemoteRoom m c s p.message
  transport : (ringList s.transport_ready).length < s.transport_ready.slots.val.length
  auth : ∀ r, p.message = .UserauthRequest r → p.service_allowed = true →
    (view m c s).service = some (SshSpec.«name» "ssh-userauth") → AuthFits m c s r

/-- RFC 4253 sections 10-11, RFC 4252 sections 5-6: `process_message` is
`processArm` of the view. -/
theorem process_message_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) (lim : Limits s.settings)
    (laws : Laws bi wi ai m c s.world) (p : engine.Inbound B N) {n : Std.U8}
    (hn : n.val = SshSpec.Message.number (msg m p.message)) (room : ProcessRoom m c s p) :
    ∃ s', auth.Ssh.process_message bi wi ai s p n = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = processArm c (view m c s) (inbound m p) := by
  have out := room.out
  have notices := room.notices
  have batch := room.batch
  have nfits : (ringList s.notices).length < s.notices.slots.val.length := by omega
  have rfits : (ringList s.ready).length < s.ready.slots.val.length := by
    have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out nfits
    engine.PROTOCOL_ERROR
  rw [protocol_error] at vdis
  have act := connection_active_spec bi wi ai m c s laws
  obtain ⟨o, ho, hov⟩ := active_service_spec bi wi ai m c s laws
  obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.notices _ wf.notices
    (types.Notice.ServiceMessage o p.payload) nfits
  have wfN : Wf { s with notices := r1 } :=
    { wf with notices := ringWf_of_holds hh1, caps := wf.caps.keep rfl rfl hl1 rfl rfl rfl rfl rfl }
  have vN : view m c { s with notices := r1 } = { view m c s with notices := (view m c s).notices ++
      [.serviceMessage ((SshSpec.activeService (view m c s)).getD []) (m.bytes p.payload)] } := by
    change { view m c s with notices := (ringList r1).map (notice m) } = _
    rw [ringList_of_holds hh1, ← hov]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  obtain ⟨t1, hpt, hht, hlt⟩ := push_spec s.transport_ready _ wf.transportReady
    (types.Msg.Unimplemented p.sequence) room.transport
  have wfT : Wf { s with transport_ready := t1 } :=
    { wf with transportReady := ringWf_of_holds hht,
              caps := wf.caps.keep rfl rfl rfl hlt rfl rfl rfl rfl }
  have vT : view m c { s with transport_ready := t1 } = { view m c s with
      transportReady := (view m c s).transportReady ++ [.unimplemented (u32 p.sequence)] } := by
    change { view m c s with transportReady := (ringList t1).map (msg m) } = _
    rw [ringList_of_holds hht]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  have dataRoom := room.data
  have remoteRoom := room.remote
  have authRoom := room.auth
  obtain ⟨x, payload, seq, allowed⟩ := p
  simp only at hn dataRoom remoteRoom authRoom hp1 hpt vN vT
  unfold auth.Ssh.process_message processArm
  simp only [inbound]
  cases x
  case Unrecognized num body =>
    simp only [msg] at hn ⊢
    by_cases big : 80 ≤ n.val
    · cases hca : SshSpec.connectionActive (view m c s)
      · refine ⟨_, by simp [act, hca, big, ho, hp1], wfN, ⟨rfl, rfl⟩, ?_⟩
        rw [vN]
        have : SshSpec.activeService (view m c s) != some (SshSpec.«name» "ssh-connection") :=
          by simpa [SshSpec.connectionActive] using hca
        simp [← hn, big, this]
      · refine ⟨_, by simp [act, hca, big, hpt], wfT, ⟨rfl, rfl⟩, ?_⟩
        rw [vT]
        have : (SshSpec.activeService (view m c s) != some (SshSpec.«name» "ssh-connection")) =
            false := by simpa [SshSpec.connectionActive] using hca
        simp [← hn, this]
    · refine ⟨_, by simp [big, hpt], wfT, ⟨rfl, rfl⟩, ?_⟩
      rw [vT]
      simp [← hn, big]
  case ServiceRequest label =>
    obtain ⟨s', h', w', k', v'⟩ := service_request_spec bi wi ai m c s wf laws out nfits rfits
      label allowed
    exact ⟨s', h', w', k', by rw [v']; rfl⟩
  case UserauthRequest request =>
    have started := userauth_started_spec bi wi ai m c s laws
    by_cases go : allowed = true ∧ (view m c s).service = some (SshSpec.«name» "ssh-userauth")
    · obtain ⟨s', h', w', k', v'⟩ := authenticate_spec bi wi ai m c s wf laws rfits request
        (authRoom request rfl go.1 go.2)
      refine ⟨s', by simp [go.1, started, go.2]; exact h', w', k', ?_⟩
      rw [v']
      simp [msg, go.1, go.2]
    · refine ⟨dis, ?_, wdis, kdis, ?_⟩
      · by_cases a : allowed = true
        · have b : ¬ (view m c s).service = some (SshSpec.«name» "ssh-userauth") := fun h => go ⟨a, h⟩
          simp [a, started, b, hdis]
        · simp [a, hdis]
      · rw [vdis]
        by_cases a : allowed = true
        · have b : ¬ (view m c s).service = some (SshSpec.«name» "ssh-userauth") := fun h => go ⟨a, h⟩
          simp [msg, a, b]
        · simp [msg, a]
  case UserauthFailure | UserauthFailureMethods | UserauthSuccess | UserauthBanner |
      UserauthPkOk | UserauthPasswdChangereq =>
    all_goals
      refine ⟨_, by simp [hpt], wfT, ⟨rfl, rfl⟩, ?_⟩
      rw [vT]
      simp [msg]
  all_goals
    cases allowed
    case false =>
      exact ⟨dis, by simp [hdis], wdis, kdis, by rw [vdis]; simp [msg]⟩
    cases hca : SshSpec.connectionActive (view m c s)
    case true =>
      obtain ⟨s', h', w', k', v'⟩ := connection_message_spec bi wi ai m c s wf ag lim laws _
        ⟨out, notices, batch, dataRoom rfl hca, remoteRoom rfl hca⟩
      exact ⟨s', by simp [act, hca]; exact h', w', k', by rw [v']; simp [msg]⟩
    by_cases big : 80 ≤ n.val
    · refine ⟨_, by simp [act, hca, big, ho, hp1], wfN, ⟨rfl, rfl⟩, ?_⟩
      rw [vN]
      simp only [msg] at hn
      simp [msg, ← hn, big]
    · refine ⟨dis, by simp [act, hca, big, hdis], wdis, kdis, ?_⟩
      rw [vdis]
      simp only [msg] at hn
      simp [msg, ← hn, big]

end SshRefines

#print axioms SshRefines.number_spec
#print axioms SshRefines.active_service_spec
#print axioms SshRefines.process_message_spec
