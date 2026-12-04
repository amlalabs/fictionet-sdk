import DhcpEngine.Step.Client.Stage.Recv.Quiet

/-! # A received message the client does not act on

Reading a message rebuilds the option index and may reuse the scratch
arena; neither is part of the client's state as the RFC reads it
(`stateOf`). A receive that changes nothing else keeps the invariant
(`inv_frame`): from a stopped client it is no step (`recv_stopped`), from
any other it is the spec step that leaves the state as it was, a discard
(`recv_noop`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

section Noop

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The client with a new option index and scratch arena. -/
abbrev reread (c : Client B M V D W S OFFERS OUT) (i : dhcp.Index) (scr : S) :
    Client B M V D W S OFFERS OUT :=
  withScratch { c with index := i } scr

/-- The scratch arena holds a whole message. -/
def Floor (scr : S) : Prop :=
  ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scr = ok sc → 65507 ≤ sc.val.length

theorem reread_self (c : Client B M V D W S OFFERS OUT) : reread c c.index c.arenas.scratch = c := rfl

/-- The fields each phase sets do not include the index or the scratch
arena. -/
theorem shape_reread (c : Client B M V D W S OFFERS OUT) (i : dhcp.Index) (scr : S)
    (h : Shape asRef c) : Shape asRef (reread c i scr) :=
  { h with started_le := h.started_le }

/-- A new index and scratch arena that holds a whole message keep the
invariant. -/
theorem inv_frame {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : dhcp.Index) (scr : S)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfl : Floor inst scr) :
    Inv asRef inst EInst config vals entropy (reread c i scr) g T :=
  { hinv with shape := shape_reread asRef c i scr hinv.shape, scratch_room := hfl }

theorem state_reread (c : Client B M V D W S OFFERS OUT) (i : dhcp.Index) (scr : S) (g : Ghost) :
    stateOf asRef inst (reread c i scr) g = stateOf asRef inst c g := rfl

/-- A receive leaves the ghost as it was unless it takes the client from
REBOOTING to INIT. -/
theorem ghost_recv_keep (g : Ghost) (s : Dhcp.ClientState) (msg : Dhcp.Message) (now : Nat)
    (c₁ : Client B M V D W S OFFERS OUT)
    (h : ¬ (s.phase = .rebooting ∧ phaseOf c₁.phase = .init ∧ msg.msgType = some .nak)) :
    ghostNext g s (.recv msg false now) c₁ [] = g := by
  unfold ghostNext
  simp only [List.filter_nil, List.getLast?_nil, h, ↓reduceIte]

/-- A stopped client takes no step: the receive keeps the invariant. -/
theorem recv_stopped {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : dhcp.Index) (scr : S)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfl : Floor inst scr) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, none, reread c i scr⟩ ∧
      Grow c (reread c i scr) ∧ Settles asRef cl inst EInst entropy 3 (reread c i scr) := by
  refine ⟨⟨?_, fun j hj hle => ?_⟩, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  · simp only [stepsOf, List.append_nil]
    exact inv_frame asRef inst EInst c g T i scr hinv hfl
  · simp only [stepsOf, List.append_nil] at hj
    omega

/-- A receive the client does not act on, from a client that is not
stopped, is the spec step that leaves the state as it was. -/
theorem recv_noop {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : dhcp.Index) (scr : S)
    (msg : Dhcp.Message)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfl : Floor inst scr)
    (hp : c.phase ≠ .Stopped)
    (hlease : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false))
    (hnext : c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false)
    (hstep : Dhcp.ClientStep (stateOf asRef inst c g) (.recv msg false c.now.val)
      (stateOf asRef inst c g) []) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv msg false c.now.val), reread c i scr⟩ ∧
      Grow c (reread c i scr) ∧ Settles asRef cl inst EInst entropy 3 (reread c i scr) := by
  have hnt : T ≠ [] := fun h => hp (hinv.start h).1
  have hg : ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) (reread c i scr) [] = g := by
    apply ghost_recv_keep
    rintro ⟨h1, h2, -⟩
    simp only [stateOf] at h1
    rw [h1] at h2
    cases h2
  have hinv' := inv_frame asRef inst EInst c g T i scr hinv hfl
  refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c (reread c i scr) msg hinv hnt
  · simp [sendsIn]
  · rfl
  · rw [hg]; exact hstep
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hlease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hlease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hnext
  · rw [hg]
    intro hw
    exact ⟨hw, rfl, (state_waiting asRef inst c g hw).1, rfl⟩
  · rfl
  · exact hinv'.config_eq
  · exact hinv'.values
  · exact hinv'.queue
  · exact hinv'.queue_room
  · exact hinv'.shape
  · exact hinv'.scratch_room
  · rw [hg]; exact hinv.no_reuse
  · rw [hg]; exact hinv.tried

end Noop

end DhcpClientRecv
