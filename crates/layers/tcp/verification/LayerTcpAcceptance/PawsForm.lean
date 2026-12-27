import LayerTcpAcceptance.PawsAndRetry
import LayerTcpAcceptance.SettleFormMeets
import TcpLayer.Lemmas.Refusals.Finish

/-! # When a log can be finished with every segment PAWS refused answered

`pawsForm` asks more of a finished log than `settleForm`: the answers. So a log can be finished by it
at `t` when it can by `settleForm`, and those answers are due at `t` (`paws_recoverable_iff`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerTopRefusals

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv}
  {h : List LayerEvSettle} {t : Nat}

/-- `settleForm` of the host that `c` starts. -/
noncomputable abbrev settleFormOf (c : TcpInit M Bf Rn Rw Ow) :=
  settleForm c.config c.key c.cookieKey c.deviceMtu.val

/-- The relation of `tcp_meets_settle_form` for the host that `c` starts. -/
abbrev GivesOf (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (c : TcpInit M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop :=
  GivesRel mem laws c.config c.key c.cookieKey c.deviceMtu.val

/-- The answers to segments PAWS refused, due at `t`, in the log of the host that `c` starts. -/
abbrev AnswersDue (c : TcpInit M Bf Rn Rw Ow) (l : List TcpSettleEv) (t : Nat) : Prop :=
  RefusalsDue (tcpLocalConfigOf c.config.receive_bytes c.deviceMtu.val) c.key 0 tcpEndpointConfig (project l)
    (tcpCookieTags c.cookieKey) t

/-- All of them answered. -/
abbrev AllAnswered (c : TcpInit M Bf Rn Rw Ow) (l : List TcpSettleEv) : Prop :=
  RefusalsAnswered (tcpLocalConfigOf c.config.receive_bytes c.deviceMtu.val) c.key 0 tcpEndpointConfig
    (project l) (tcpCookieTags c.cookieKey)

theorem pawsForm_latest (l : List TcpSettleEv) : (pawsForm c).latest l = (settleFormOf c).latest l := by
  induction l with
  | nil => rfl
  | cons e rest ih => exact congrArg (max _) ih

theorem pawsForm_clock (l : List TcpSettleEv) (now : U64) :
    (pawsForm c).clock l now = (settleFormOf c).clock l now :=
  congrArg (max _) (pawsForm_latest l)

/-- What TCP drops without an answer is what the rules let it drop (`refused_action`). -/
theorem paws_finished_iff : (pawsForm c).Finished l ↔ (settleFormOf c).Finished l ∧ AllAnswered c l := by
  unfold AllAnswered
  rw [tcpCookieTags_eq_map]
  refine and_congr_right fun _ => ⟨fun all cs reads nm named inc member i x found refused kept => ?_,
    fun all cs reads nm named inc member i x found refused => ?_⟩
  · exact (all cs reads nm named inc member i x found refused).resolve_left fun drop => kept drop.1
  · by_cases dropped : x.d.action = .dropSilent
    · refine .inl ⟨dropped, ?_⟩
      rcases refused_action reads named member found refused with replies | reopens | ⟨-, why⟩
      · rw [dropped] at replies; cases replies
      · rw [dropped] at reopens; cases reopens
      · exact why
    · exact .inr (all cs reads nm named inc member i x found refused dropped)

/-- The relation of the release theorem on the base log. -/
theorem GivesRel.base (given : GivesOf mem laws c s l h) :
    ∃ hBase, TcpTopRel mem laws c.config c.key c.cookieKey c.deviceMtu.val s (project l) hBase := by
  obtain ⟨⟨-, hBase, base, -⟩, -⟩ := given
  exact ⟨hBase, base.toRel⟩

theorem clock_of_given (given : GivesOf mem laws c s l h) : s.clock.val = (settleFormOf c).latest l := by
  obtain ⟨_, rel⟩ := given.base
  exact rel.clock_inv.clock_eq.trans <| ((resolution_latest _).trans (strict_latest _)).symm.trans
    ((settleForm_latest l).trans (settle_latest_eq (config := c.config) (key := c.key) (cookieKey := c.cookieKey)
      (deviceMtu := c.deviceMtu.val) given.1.1.allowed.2)).symm

/-- `settleForm`'s own events are the base log's. -/
theorem settle_recoverable_base (given : GivesOf mem laws c s l h) :
    (settleFormOf c).Recoverable l t ↔
      (tcpHostForm c.config.receive_bytes c.deviceMtu.val c.key
        (tcpCookieTags c.cookieKey)).Recoverable (project l) t := by
  have allowed := given.1.1.allowed
  have iff_ := settle_recoverable_iff (config := c.config) (key := c.key) (cookieKey := c.cookieKey)
    (deviceMtu := c.deviceMtu.val) allowed.2 t
  refine (show (settleFormOf c).Recoverable l t ↔ _ from iff_).trans ⟨?_, fun before => ?_⟩
  · rintro ⟨ext, own, later, finished, -⟩
    exact form_recoverable_weaken ⟨ext, own, later, finished⟩
  · obtain ⟨waits, trace⟩ := allowed.1.2
    exact recoverable_with_resolution trace (form_recoverable_strict before allowed.1.1.2.2.2.2.2.2.2)

theorem paws_recoverable_iff (given : GivesOf mem laws c s l h) (later : (settleFormOf c).latest l ≤ t) :
    (pawsForm c).Recoverable l t ↔ (settleFormOf c).Recoverable l t ∧ AnswersDue c l t := by
  obtain ⟨hBase, rel⟩ := given.base
  constructor
  · rintro ⟨ext, own, from_, finished⟩
    obtain ⟨settled, answered⟩ := paws_finished_iff.mp finished
    refine ⟨⟨ext, own, from_, settled⟩, ?_⟩
    obtain ⟨ext, rfl, ownBase⟩ := own_list_eq_map_base (config := c.config) (key := c.key)
      (cookieKey := c.cookieKey) (deviceMtu := c.deviceMtu.val) own
    have times : ∀ e ∈ ext, ∀ ta, e.time = some ta → t ≤ ta := fun e inside =>
      from_ (.base e) (List.mem_map_of_mem inside)
    obtain ⟨_, reads, rows, -⟩ := rel.witness
    obtain ⟨⟨⟨⟨_, reads', -⟩, -⟩, -⟩, -⟩ := settled
    unfold AllAnswered at answered
    rw [project_append, project_map_base] at answered reads'
    refine refusalsDue_of_longer reads (cleanStarts rows) times (fun g inside ta time => ?_) reads' answered
    obtain ⟨e, listed, same⟩ := TcpLayerTopHandshakeHostSpecs.mem_toHostLog_of_own_time
      (recvCap := c.config.receive_bytes) (key := c.key) (cookieKey := c.cookieKey)
      (deviceMtu := c.deviceMtu.val) ownBase inside time
    exact times e listed ta same
  · rintro ⟨before, due⟩
    obtain ⟨ext, own, from_, finished, answered⟩ := recoverable_answered rel
      (by rw [clock_of_given given]; exact later) ((settle_recoverable_base given).mp before) due
    have allowed := given.1.1.allowed
    obtain ⟨waits, trace⟩ := allowed.1.2
    refine ⟨ext.map TcpSettleEv.base, fun e inside => ?_, fun e inside => ?_, paws_finished_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · obtain ⟨e, listed, rfl⟩ := List.mem_map.mp inside
      exact (settle_own_iff (config := c.config) (key := c.key) (cookieKey := c.cookieKey)
        (deviceMtu := c.deviceMtu.val) (.base e)).mpr ⟨e, rfl, own e listed⟩
    · obtain ⟨e, listed, rfl⟩ := List.mem_map.mp inside
      exact from_ e listed
    · rw [project_append, project_map_base]
      dsimp only
      rw [settledBefore_append_base]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := finished
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, hostReceiveRefusedOk_append allowed.1.1.2.2.2.2.2.2.2
        fun e listed => CallsEv.receiveQuiet_of_above_nil (own e listed).2⟩, ?_⟩
      exact resolutionTrace_own_suffix trace own
    · exact (settleFlushTimeOk_append_map_base l ext).mpr allowed.2
    · unfold AllAnswered
      rw [project_append, project_map_base]
      exact answered

end TcpLayerAcceptance
