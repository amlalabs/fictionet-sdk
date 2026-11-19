import SshRefines.ReceiveClose
import SshRefines.AnswerGlobal
import SshRefines.SentChannel

/-! # The peer's reply to one of our global requests (RFC 4254 sections 4, 7.1)

`drop_remote_forwards_spec`: `drop_remote_forwards` removes every requested
remote forwarding equal to the target and keeps the others in order.

`receive_global_reply_spec`: `receive_global_reply` is
`SshSpec.receiveGlobalReply` of the view: a reply with no request waiting is
a protocol error; otherwise the oldest request leaves `global_out` with a
result notice, and a tcpip-forward or cancel reply updates the remote
forwardings, with the port the peer allocated for a zero-port request. The
machine limit (owner decision 1) of the one push, `RemoteFits`, is asked
only for an accepted zero-port tcpip-forward with an allocated port in
range, where the Rust pushes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The engine state as the tuple the translated loops return. -/
def stateTuple (s : engine.Ssh B W A N M) :=
  (s.closed, s.identification_sent, s.send_sequence, s.receive_sequence, s.unaccounted,
    s.send_epoch, s.receive_epoch, s.transmitted, s.now, s.key_since, s.random_index, s.output,
    s.ready, s.transport_ready, s.inbox, s.notices, s.channels, s.send_material,
    s.receive_material, s.exchange, s.session_id, s.peer_identification, s.service, s.auth,
    s.openings, s.local_forwards, s.remote_forwards, s.global_in, s.global_out, s.spare,
    s.settings, s.world, s.accounts)

/-- The loop of `drop_remote_forwards`: from place `pos` on, every
forwarding equal to the target is removed and the others are kept, in
order; the rest of the state is left. -/
theorem drop_remote_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (addr : B)
    (port : Std.U32) :
    ∀ (rest done : List (world.Forward B)) (s : engine.Ssh B W A N M) (pos : Usize),
      Laws bi wi ai m c s.world → OrdHolds s.remote_forwards (done ++ rest) →
      pos.val = done.length →
      ∃ o', connection.Ssh.drop_remote_forwards_loop bi wi ai s addr port pos =
          ok (stateTuple { s with remote_forwards := o' }) ∧
        OrdHolds o' (done ++ rest.filter (fun f => !decide (forward m f = target m addr port))) := by
  intro rest
  induction rest with
  | nil =>
    intro done s pos laws h hp
    have stop : ¬ pos < s.remote_forwards.len := by have := h.1; simp at this; scalar_tac
    refine ⟨s.remote_forwards, ?_, by simpa using h⟩
    rw [connection.Ssh.drop_remote_forwards_loop]
    simp only [ring.Ordered.impl.len, bind_ok, stop, ↓reduceIte]
    rfl
  | cons f rest ih =>
    intro done s pos laws h hp
    have hl := h.1
    simp only [List.length_append, List.length_cons] at hl
    have go : pos < s.remote_forwards.len := by scalar_tac
    have at_ : (done ++ f :: rest)[pos.val]? = some f := by
      rw [hp, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have isEq : connection.Ssh.remote_forward_is bi wi ai s pos addr port =
        ok (decide (forward m f = target m addr port)) := by
      simp only [connection.Ssh.remote_forward_is, OrderedProofs.get_spec h, at_, bind_ok,
        same_forward_spec laws]
    by_cases same : forward m f = target m addr port
    · have inside : pos.val < (done ++ f :: rest).length := by simp; omega
      obtain ⟨o1, ho1, hh1⟩ := OrderedProofs.remove_spec h pos inside
      have erase : (done ++ f :: rest).eraseIdx pos.val = done ++ rest := by
        rw [hp, List.eraseIdx_append_of_length_le (le_refl _), Nat.sub_self]; rfl
      rw [erase] at hh1
      obtain ⟨o', hloop, hh'⟩ := ih done { s with remote_forwards := o1 } pos laws hh1 hp
      refine ⟨o', ?_, by simpa [List.filter_cons, same] using hh'⟩
      rw [connection.Ssh.drop_remote_forwards_loop]
      simp only [ring.Ordered.impl.len, bind_ok, go, ↓reduceIte, isEq, same, decide_true, ho1]
      exact hloop
    · obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have := h.2.1; have := s.remote_forwards.slots.property; scalar_tac))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      obtain ⟨o', hloop, hh'⟩ := ih (done ++ [f]) s p1 laws (by simpa using h)
        (by simp; omega)
      refine ⟨o', ?_, by simpa [List.filter_cons, same] using hh'⟩
      rw [connection.Ssh.drop_remote_forwards_loop]
      simp only [ring.Ordered.impl.len, bind_ok, go, ↓reduceIte, isEq, same, decide_false,
        Bool.false_eq_true, hp1]
      exact hloop

/-- `drop_remote_forwards` keeps the requested remote forwardings that differ
from the target, in order. -/
theorem drop_remote_forwards_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    {fs : List (world.Forward B)} (h : OrdHolds s.remote_forwards fs) (addr : B)
    (port : Std.U32) :
    ∃ o', connection.Ssh.drop_remote_forwards bi wi ai s addr port =
        ok { s with remote_forwards := o' } ∧
      OrdHolds o' (fs.filter (fun f => !decide (forward m f = target m addr port))) := by
  obtain ⟨o', hloop, hh⟩ := drop_remote_loop_spec bi wi ai m c addr port fs [] s 0#usize laws
    (by simpa using h) rfl
  refine ⟨o', ?_, by simpa using hh⟩
  simp [connection.Ssh.drop_remote_forwards, hloop, stateTuple]

/-- The kept forwardings read as the spec's filter. -/
theorem drop_view (m : Model B N M A) (fs : List (world.Forward B)) (addr : B) (port : Std.U32) :
    (fs.filter (fun f => !decide (forward m f = target m addr port))).map (forward m) =
      (fs.map (forward m)).filter (fun f => f != (⟨m.bytes addr, u32 port⟩ : SshSpec.Forward)) := by
  have hf : ((fun f => f != (⟨m.bytes addr, u32 port⟩ : SshSpec.Forward)) ∘ forward m) =
      (fun f => !decide (forward m f = target m addr port)) := by
    funext f
    show (!(forward m f == target m addr port)) = !decide (forward m f = target m addr port)
    rw [Bool.not_inj_iff]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq]; exact decide_eq_true_iff.symm)
  rw [List.filter_map, hf]

/-- Owner decision 1: an accepted zero-port tcpip-forward whose allocated
port is in range records one more remote forwarding, which must fit in
memory. Asked only there, where the Rust pushes. -/
def ReplyGrows (c : SshSpec.Config) (a : SshSpec.State) (success : Bool) (data : SshSpec.Bytes) :
    Prop :=
  success = true ∧ ∃ addr actual, (a.globalOut.head?.map (·.request)) = some (.tcpipForward addr 0) ∧
    c.codec.parseBoundPort data = some actual ∧ 1024 ≤ actual.toNat ∧ actual.toNat < 65536

/-- RFC 4254 sections 4, 7.1: `receive_global_reply` is
`SshSpec.receiveGlobalReply` of the view. -/
theorem receive_global_reply_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length + 1 < s.notices.slots.val.length)
    (success : Bool) (data : B)
    (remote : ReplyGrows c (view m c s) success (m.bytes data) → RemoteFits (view m c s)) :
    ∃ s', connection.Ssh.receive_global_reply bi wi ai s success data = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = SshSpec.receiveGlobalReply c (view m c s) success (m.bytes data) := by
  have gv : (view m c s).globalOut = (ringList s.global_out).map (pendingGlobal m) := rfl
  obtain ⟨r, hpop, hr, hrl⟩ := pop_spec s.global_out _ wf.globalOut
  unfold connection.Ssh.receive_global_reply SshSpec.receiveGlobalReply
  rw [gv]
  generalize hq : ringList s.global_out = queue at hpop hr
  cases queue with
  | nil =>
    let s0 : engine.Ssh B W A N M := { s with global_out := r }
    have wf0 : Wf s0 :=
      { wf with globalOut := ringWf_of_holds hr,
                caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl hrl }
    obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s0 wf0 laws out
      (show (ringList s.notices).length < s.notices.slots.val.length by omega) engine.PROTOCOL_ERROR
    rw [protocol_error] at vdis
    have v0 : view m c s0 = view m c s := by
      change { view m c s with globalOut := (ringList r).map (pendingGlobal m) } = view m c s
      have e : (view m c s).globalOut = List.map (pendingGlobal m) ([] : List (engine.PendingGlobal B)).tail := by
        rw [gv, hq]; rfl
      rw [ringList_of_holds hr, ← e]
    simp only [List.head?_nil] at hpop
    refine ⟨dis, by simp [hpop]; exact hdis, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
    rw [vdis, v0]
    rfl
  | cons q tail =>
  simp only [List.head?_cons, List.tail_cons] at hpop hr
  obtain ⟨sl, hsl, hslv⟩ := laws.asRef data
  have hnil : sl.val = [] ↔ m.bytes data = [] := by rw [← hslv, List.map_eq_nil_iff]
  obtain ⟨pr, hpr, hprv⟩ := laws.parseBoundPort data
  obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.notices _ wf.notices
    (types.Notice.GlobalResult q.request success data) (by omega)
  let s1 : engine.Ssh B W A N M := { s with notices := r1, global_out := r }
  have wf1 : Wf s1 :=
    { wf with notices := ringWf_of_holds hh1, globalOut := ringWf_of_holds hr,
              caps := wf.caps.keep rfl rfl hl1 rfl rfl rfl rfl hrl }
  have v1 : view m c s1 =
      { view m c s with globalOut := tail.map (pendingGlobal m),
                        notices := (view m c s).notices ++
                          [.globalResult (globalReq m q.request) success (m.bytes data)] } := by
    change { view m c s with notices := (ringList r1).map (notice m),
                             globalOut := (ringList r).map (pendingGlobal m) } = _
    rw [ringList_of_holds hh1, ringList_of_holds hr]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s1 wf1 laws out
    (by change (ringList r1).length < r1.slots.val.length
        rw [ringList_of_holds hh1, hl1, List.length_append]; simp; omega) engine.PROTOCOL_ERROR
  rw [protocol_error, v1] at vdis
  have rf1 : OrdHolds s1.remote_forwards (orderedList s.remote_forwards) := wf.remoteForwards
  -- The drop of the target, shared by three branches.
  have dropped : ∀ addr port, ∃ s2, connection.Ssh.drop_remote_forwards bi wi ai s1 addr port =
      ok s2 ∧ Wf s2 ∧ Keeps s s2 ∧
      view m c s2 = { view m c s1 with
                      remoteForwards := (view m c s1).remoteForwards.filter
                        (fun f => f != (⟨m.bytes addr, u32 port⟩ : SshSpec.Forward)) } := by
    intro addr port
    obtain ⟨o', hd, hh⟩ := drop_remote_forwards_spec bi wi ai m c s1 laws rf1 addr port
    have rfw : OrdWf o' := by unfold OrdWf; rw [orderedList_of_holds hh]; exact hh
    refine ⟨_, hd,
      { wf1 with remoteForwards := rfw,
                 caps := wf1.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
    change { view m c s1 with remoteForwards := (orderedList o').map (forward m) } = _
    rw [orderedList_of_holds hh, drop_view]
    rfl
  obtain ⟨want, req⟩ := q
  cases req <;> simp only at hpop hp1
  case Other label body =>
    refine ⟨s1, by simp [hpop, hsl, hpr, hp1]; rfl, wf1, ⟨rfl, rfl⟩, ?_⟩
    rw [v1]
    rfl
  case CancelTcpipForward addr port =>
    have cl := laws.cloneBytes addr
    by_cases de : m.bytes data = []
    case neg =>
      refine ⟨dis, ?_, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
      · simp [hpop, hsl, cl, core.slice.Slice.is_empty, hnil, de, hpr, hp1]
        exact hdis
      · rw [vdis]
        simp [pendingGlobal, globalReq, de]
    cases success
    case false =>
      refine ⟨s1, ?_, wf1, ⟨rfl, rfl⟩, ?_⟩
      · simp [hpop, hsl, cl, core.slice.Slice.is_empty, hnil, de, hpr, hp1]
        rfl
      · simp [pendingGlobal, globalReq, de, v1]
    case true =>
      obtain ⟨s2, h2, wf2, k2, v2⟩ := dropped addr port
      refine ⟨s2, ?_, wf2, k2, ?_⟩
      · simp [hpop, hsl, cl, core.slice.Slice.is_empty, hnil, de, hpr, hp1]
        exact h2
      · rw [v2, v1]
        simp [pendingGlobal, globalReq, de]
  case TcpipForward addr port =>
    have cl := laws.cloneBytes addr
    cases success
    case false =>
      obtain ⟨s2, h2, wf2, k2, v2⟩ := dropped addr port
      refine ⟨s2, ?_, wf2, k2, ?_⟩
      · simp [hpop, hsl, cl, hpr, hp1]
        exact h2
      · rw [v2, v1]
        simp [pendingGlobal, globalReq]
    case true =>
    by_cases pz : port = 0#u32
    case neg =>
      have pz' : ¬ u32 port = 0 := fun e => pz ((u32_eq_zero port).mp e)
      by_cases de : m.bytes data = []
      · refine ⟨s1, ?_, wf1, ⟨rfl, rfl⟩, ?_⟩
        · simp [hpop, hsl, cl, core.slice.Slice.is_empty, hnil, de, hpr, hp1, pz]
          rfl
        · simp [pendingGlobal, globalReq, de, pz', v1]
      · refine ⟨dis, ?_, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
        · simp [hpop, hsl, cl, core.slice.Slice.is_empty, hnil, de, hpr, hp1, pz]
          exact hdis
        · rw [vdis]
          simp [pendingGlobal, globalReq, de, pz']
    subst pz
    have z : u32 (0#u32) = 0 := (u32_eq_zero _).mpr rfl
    cases pr with
    | none =>
      refine ⟨dis, ?_, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
      · simp [hpop, hsl, cl, hpr, hp1]
        exact hdis
      · rw [vdis]
        simp [pendingGlobal, globalReq, z, ← hprv]
    | some actual =>
    have pv : c.codec.parseBoundPort (m.bytes data) = some (u32 actual) := by rw [← hprv]; rfl
    by_cases lo : actual.val < 1024
    · refine ⟨dis, ?_, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
      · simp [hpop, hsl, cl, hpr, hp1, lo]
        exact hdis
      · rw [vdis]
        simp [pendingGlobal, globalReq, z, pv, u32_toNat', lo]
    by_cases hi : 65536 ≤ actual.val
    · refine ⟨dis, ?_, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
      · simp [hpop, hsl, cl, hpr, hp1, lo, hi]
        exact hdis
      · rw [vdis]
        simp [pendingGlobal, globalReq, z, pv, u32_toNat', hi]
    -- The forwarding is recorded with the allocated port.
    obtain ⟨o', hd, hh⟩ := drop_remote_forwards_spec bi wi ai m c s1 laws rf1 addr 0#u32
    have grows : ReplyGrows c (view m c s) true (m.bytes data) :=
      ⟨rfl, m.bytes addr, u32 actual, by rw [gv, hq]; simp [pendingGlobal, globalReq, z], pv,
        by rw [u32_toNat']; omega, by rw [u32_toNat']; omega⟩
    have fits : (List.filter (fun f => !decide (forward m f = target m addr 0#u32))
        (orderedList s.remote_forwards)).length < Usize.max := by
      have := remote grows
      simp only [RemoteFits, view, List.length_map] at this
      have := List.length_filter_le (fun f => !decide (forward m f = target m addr 0#u32))
        (orderedList s.remote_forwards)
      omega
    obtain ⟨o1, hp, hh1⟩ := OrderedProofs.push_spec hh ({ address := addr, port := actual } :
      world.Forward B) fits
    have rfw : OrdWf o1 := by unfold OrdWf; rw [orderedList_of_holds hh1]; exact hh1
    refine ⟨{ s with notices := r1, global_out := r, remote_forwards := o1 }, ?_,
      { wf1 with remoteForwards := rfw,
                 caps := wf1.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
    · have hd' : connection.Ssh.drop_remote_forwards bi wi ai { s with notices := r1, global_out := r }
          addr 0#u32 = ok { s with notices := r1, global_out := r, remote_forwards := o' } := hd
      simp [hpop, hsl, cl, hpr, hp1, lo, hi, hd', hp]
    · change { view m c s1 with remoteForwards := (orderedList o1).map (forward m) } = _
      rw [orderedList_of_holds hh1, List.map_append, drop_view, v1]
      simp [pendingGlobal, globalReq, z, pv, u32_toNat', lo, hi, forward]
      rfl

end SshRefines

#print axioms SshRefines.drop_remote_forwards_spec
#print axioms SshRefines.receive_global_reply_spec
