import SshSatisfiable.Runs

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def incoming (m : Message) : Received := ⟨m, encodeMsg m⟩

/-- The actual framed length, including padding and MAC, under the current
send epoch. Ciphertext has the same length as this aligned plaintext. -/
noncomputable def packetBytes (s : State) (m : Message) : Nat :=
  let epoch := (epochOf s.sendMaterial .s2c).getD EpochState.initial
  (unencOf epoch (encodeMsg m)).length + epoch.mac.len

noncomputable def accounted (s : State) (before : State) (m : Message) : State :=
  SshSpec.transmitted config s before.sendEpoch (packetBytes before m)

noncomputable def s11 : State := accounted st10 st9 .newkeys
noncomputable def s12 : State := SshSpec.receive config s11 (incoming .newkeys)
noncomputable def s13 : State := SshSpec.receive config s12 (incoming (.serviceRequest serviceUserauth))
noncomputable def s14 : State := process config s13
noncomputable def s15 : State := SshSpec.flushService config s14
noncomputable def s16 : State := accounted s15 s14 (.serviceAccept serviceUserauth)
def login : Message := .userauthRequest alice serviceConnection (.password (nm "secret"))
noncomputable def s17 : State := SshSpec.receive config s16 (incoming login)
noncomputable def s18 : State := process config s17
noncomputable def s19 : State := SshSpec.flushService config s18
noncomputable def s20 : State := accounted s19 s18 .userauthSuccess
def global : GlobalReq := .other (nm "example@example.com") []
noncomputable def s21 : State := SshSpec.receive config s20 (incoming (.globalRequest true global))
noncomputable def s22 : State := process config s21
noncomputable def s23 : State := answerGlobal config s22 false 0
noncomputable def s24 : State := SshSpec.flushService config s23
noncomputable def s25 : State := accounted s24 s23 .requestFailure
noncomputable def s26 : State := SshSpec.receive config s25 (incoming (.channelOpen 7 65536 32768 .session))
noncomputable def s27 : State := process config s26
noncomputable def opening : Opening := ⟨0, some 7, 65536, 32768, .session, false⟩
noncomputable def s28 : State := answerOpen config s27 opening true 1
noncomputable def s29 : State := SshSpec.flushService config s28
noncomputable def s30 : State := accounted s29 s28 (.channelOpenConfirmation 7 0 65536 32755 [])
noncomputable def s31 : State := SshSpec.receive config s30 (incoming (.channelRequest 0 true .shell))
noncomputable def s32 : State := process config s31
noncomputable def ch (s : State) : Channel :=
  (channel s 0).getD (newChannel config opening 7 65536 32768)
noncomputable def s33 : State := answerRequest config s32 (ch s32) true
noncomputable def s34 : State := SshSpec.flushService config s33
noncomputable def s35 : State := accounted s34 s33 (.channelSuccess 7)
def data : Bytes := nm "hello"
noncomputable def s36 : State := SshSpec.receive config s35 (incoming (.channelData 0 data))
noncomputable def s37 : State := process config s36
noncomputable def s38 : State := readData s37 (ch s37) data.length
noncomputable def s39 : State := SshSpec.receive config s38 (incoming (.channelEof 0))
noncomputable def s40 : State := process config s39
noncomputable def s41 : State :=
  { putChannel s40 { ch s40 with eofDelivered := true } with notices := s40.notices ++ [.eof 0] }
noncomputable def s42 : State := reportExit s41 (ch s41) (.exitStatus 0)
noncomputable def s43 : State := SshSpec.flushService config s42
noncomputable def s44 : State := accounted s43 s42 (.channelRequest 7 false (.exitStatus 0))
noncomputable def s45 : State := closeChannel s44 (ch s44)
noncomputable def s46 : State := SshSpec.flushService config s45
noncomputable def s47 : State := accounted s46 s45 (.channelClose 7)
noncomputable def s48 : State := SshSpec.receive config s47 (incoming (.channelClose 0))
noncomputable def s49 : State := process config s48
noncomputable def s50 : State :=
  { s49 with
    channels := s49.channels.filter (fun old => old.localId != 0),
    requestsIn := fun id => if id = 0 then [] else s49.requestsIn id,
    requestsOut := fun id => if id = 0 then [] else s49.requestsOut id,
    notices := s49.notices ++ [.closed 0] }

theorem unique_enabled {s t : State} {i : Input}
    (enabled : EngineStep config s i t)
    (det : ∀ t', EngineStep config s i t' → t' = t)
    (transport : i ≠ .drainTransport) (notice : i ≠ .drainNotice)
    (live : t.closed = false) :
    ∀ o' t', Transition config s i o' t' → o' = observe s i ∧ t' = t := by
  intro o' t' step
  cases step with
  | step _ _ _ hs => exact ⟨rfl, det _ hs⟩
  | refused _ _ _ disabled => exact False.elim (disabled ⟨t, enabled⟩)
  | emptyTransport => exact False.elim (transport rfl)
  | emptyNotice => exact False.elim (notice rfl)
  | silentFailure _ _ _ _ _ _ _ hs _ closed =>
    rw [det _ hs, live] at closed
    cases closed

theorem receive_step (s : State) (m : Message) (live : s.closed = false)
    (peer : s.peerIdentification.isSome = true) (ours : s.identificationSent = true)
    (room : receiveRoom config s) (stillLive : (SshSpec.receive config s (incoming m)).closed = false) :
    impl.step (config, s) (.receive (incoming m)) =
      some (.none, (config, SshSpec.receive config s (incoming m))) := by
  have hs := EngineStep.receive s (incoming m) live peer ours room
  exact step_eq config_valid hs
    (unique_enabled hs (fun _ h => by cases h; rfl) (by simp) (by simp) stillLive)

theorem account_step (s before : State) (m : Message) (live : s.closed = false)
    (pending : s.unaccounted = some before.sendEpoch)
    (stillLive : (accounted s before m).closed = false) :
    impl.step (config, s) (.transmitted before.sendEpoch (packetBytes before m)) =
      some (.none, (config, accounted s before m)) := by
  have hs := EngineStep.transmitted (c := config) s before.sendEpoch (packetBytes before m) live pending
  exact step_eq config_valid hs
    (unique_enabled hs (fun _ h => by cases h; rfl) (by simp) (by simp) stillLive)

theorem process_plain_step (s : State) (p : Inbound) (tail : List Inbound)
    (live : s.closed = false) (enabled : processEnabled s = true) (room : transportRoom config s) (serviceRoom : readyBatchRoom config s) (notices : noticeRoom config s) (head : s.inbox = p :: tail)
    (notData : isDataMsg p.packet.message = false) (stillLive : (process config s).closed = false)
    (requests : requestFull config s = false) :
    impl.step (config, s) .process = some (.none, (config, process config s)) := by
  have buffers : bufferFull config s = false := by
    unfold bufferFull
    rw [head]
    dsimp only
    split <;> simp_all [isDataMsg]
  have hs := EngineStep.process (c := config) s live enabled room serviceRoom notices buffers requests
  apply step_eq config_valid hs
  apply unique_enabled hs ?_ (by simp) (by simp) stillLive
  intro t ht
  cases ht with
  | process => rfl
  | excessError _ _ _ _ kind _ _ other _ _ _ message =>
    rw [head] at other
    cases other
    cases kind <;> simp_all [isDataMsg]

theorem flush_service_step (s : State) (m : Message) (tail : List Message)
    (live : s.closed = false) (room : outputRoom config s) (notices : noticeRoom config s) (accounted : s.unaccounted = none)
    (head : s.ready = m :: tail) (allowed : maySendService s = true)
    (valid : config.codec.messageSendValid m = true) (fits : config.codec.sendFits s.sendMaterial m = true)
    (notData : isDataMsg m = false) (stillLive : (SshSpec.flushService config s).closed = false)
    (fresh : keysSpent s = false := by decide +kernel) :
    impl.step (config, s) .flushService = some (.none, (config, SshSpec.flushService config s)) := by
  have hs := EngineStep.flushService s m tail live room notices accounted head fresh allowed valid
    fits
  apply step_eq config_valid hs
  apply unique_enabled hs ?_ (by simp) (by simp) stillLive
  intro t ht
  cases ht with
  | flushService => rfl
  | serviceKeysSpent _ _ _ _ spent =>
    rw [fresh] at spent
    cases spent
  | splitData _ _ _ kind _ _ _ _ other =>
    rw [head] at other
    cases kind <;> simp_all [isDataMsg, dataMsg]
  | outputFailure m' _ _ other bad =>
    rw [head] at other
    cases other
    rw [valid, fits] at bad
    simp at bad

theorem step11 : impl.step (config, st10) (.transmitted st9.sendEpoch (packetBytes st9 .newkeys)) =
    some (.none, (config, s11)) := account_step _ _ _ rfl (by decide +kernel) (by decide +kernel)

theorem step12 : impl.step (config, s11) (.receive (incoming .newkeys)) = some (.none, (config, s12)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step13 : impl.step (config, s12) (.receive (incoming (.serviceRequest serviceUserauth))) =
    some (.none, (config, s13)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step14 : impl.step (config, s13) .process = some (.none, (config, s14)) :=
  process_plain_step _ ⟨incoming (.serviceRequest serviceUserauth), 3, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem step15 : impl.step (config, s14) .flushService = some (.none, (config, s15)) :=
  flush_service_step _ (.serviceAccept serviceUserauth) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step16 : impl.step (config, s15)
    (.transmitted s14.sendEpoch (packetBytes s14 (.serviceAccept serviceUserauth))) =
    some (.none, (config, s16)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step17 : impl.step (config, s16) (.receive (incoming login)) = some (.none, (config, s17)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step18 : impl.step (config, s17) .process = some (.none, (config, s18)) :=
  process_plain_step _ ⟨incoming login, 4, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem step19 : impl.step (config, s18) .flushService = some (.none, (config, s19)) :=
  flush_service_step _ .userauthSuccess []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step20 : impl.step (config, s19) (.transmitted s18.sendEpoch (packetBytes s18 .userauthSuccess)) =
    some (.none, (config, s20)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step21 : impl.step (config, s20) (.receive (incoming (.globalRequest true global))) =
    some (.none, (config, s21)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step22 : impl.step (config, s21) .process = some (.none, (config, s22)) :=
  process_plain_step _ ⟨incoming (.globalRequest true global), 5, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem step23 : impl.step (config, s22) (.answerGlobal false 0) = some (.none, (config, s23)) := by
  have hs := EngineStep.answerGlobal (c := config) s22 false 0 (by decide +kernel) (by unfold readyRoom; decide +kernel) (by decide +kernel)
  exact step_eq config_valid hs
    (unique_enabled hs (fun _ h => by cases h; rfl) (by simp) (by simp) (by decide +kernel))

theorem step24 : impl.step (config, s23) .flushService = some (.none, (config, s24)) :=
  flush_service_step _ .requestFailure []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step25 : impl.step (config, s24) (.transmitted s23.sendEpoch (packetBytes s23 .requestFailure)) =
    some (.none, (config, s25)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step26 : impl.step (config, s25) (.receive (incoming (.channelOpen 7 65536 32768 .session))) =
    some (.none, (config, s26)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step27 : impl.step (config, s26) .process = some (.none, (config, s27)) :=
  process_plain_step _ ⟨incoming (.channelOpen 7 65536 32768 .session), 6, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem answerOpen_det (s : State) (o : Opening) (single : s.openings = [o])
    (id : UInt32) (accepted : Bool) (reason : UInt32) :
    ∀ t, EngineStep config s (.answerOpen id accepted reason) t →
      t = answerOpen config s o accepted reason := by
  intro t ht
  cases ht with
  | answerOpen other _ _ _ _ pending =>
    have eq : other = o := by simpa only [single, List.mem_singleton] using pending
    subst other
    rfl

theorem step28 : impl.step (config, s27) (.answerOpen 0 true 1) = some (.none, (config, s28)) := by
  have onlyOpening : s27.openings = [opening] := rfl
  have hs := EngineStep.answerOpen (c := config) s27 opening true 1 (by decide +kernel) (by unfold readyRoom; decide +kernel)
    (by rw [onlyOpening]; exact List.mem_cons_self) rfl (Or.inl ⟨by decide, by decide⟩)
  apply step_eq config_valid hs
  exact unique_enabled hs (answerOpen_det _ _ onlyOpening 0 true 1)
    (by simp) (by simp) (by decide +kernel)

theorem step29 : impl.step (config, s28) .flushService = some (.none, (config, s29)) :=
  flush_service_step _ (.channelOpenConfirmation 7 0 65536 32755 []) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step30 : impl.step (config, s29)
    (.transmitted s28.sendEpoch (packetBytes s28 (.channelOpenConfirmation 7 0 65536 32755 []))) =
    some (.none, (config, s30)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step31 : impl.step (config, s30) (.receive (incoming (.channelRequest 0 true .shell))) =
    some (.none, (config, s31)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step32 : impl.step (config, s31) .process = some (.none, (config, s32)) :=
  process_plain_step _ ⟨incoming (.channelRequest 0 true .shell), 7, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem single_channel {s : State} (single : s.channels = [ch s]) {other : Channel}
    (known : channel s other.localId = some other) : other = ch s := by
  have member := List.mem_of_find?_eq_some known
  simpa only [single, List.mem_singleton] using member

theorem answerRequest_det (s : State) (single : s.channels = [ch s]) (id : UInt32) (accepted : Bool) :
    ∀ t, EngineStep config s (.answerRequest id accepted) t → t = answerRequest config s (ch s) accepted := by
  intro t ht
  cases ht with
  | answerRequest other _ _ _ _ known =>
    have eq := single_channel single known
    subst other
    rfl

theorem read_det (s : State) (single : s.channels = [ch s]) (id : UInt32) (n : Nat) :
    ∀ t, EngineStep config s (.read id n) t → t = readData s (ch s) n := by
  intro t ht
  cases ht with
  | read other _ _ _ _ _ known =>
    have eq := single_channel single known
    subst other
    rfl

theorem eof_det (s : State) (single : s.channels = [ch s]) (id : UInt32) :
    ∀ t, EngineStep config s (.deliverEof id) t →
      t = { putChannel s { ch s with eofDelivered := true } with notices := s.notices ++ [.eof (ch s).localId] } := by
  intro t ht
  cases ht with
  | deliverEof other _ known =>
    have eq := single_channel single known
    subst other
    rfl

theorem exit_det (s : State) (single : s.channels = [ch s]) (id : UInt32) (r : ChanReq) :
    ∀ t, EngineStep config s (.programExit id r) t → t = reportExit s (ch s) r := by
  intro t ht
  cases ht with
  | programExit other _ _ _ known =>
    have eq := single_channel single known
    subst other
    rfl

theorem close_det (s : State) (single : s.channels = [ch s]) (id : UInt32) :
    ∀ t, EngineStep config s (.closeAfterExit id) t → t = closeChannel s (ch s) := by
  intro t ht
  cases ht with
  | closeAfterExit other _ _ known =>
    have eq := single_channel single known
    subst other
    rfl

theorem retire_det (s : State) (single : s.channels = [ch s]) (id : UInt32) :
    ∀ t, EngineStep config s (.retire id) t →
      t = { s with
        channels := s.channels.filter (fun old => old.localId != (ch s).localId),
        requestsIn := fun n => if n = (ch s).localId then [] else s.requestsIn n,
        requestsOut := fun n => if n = (ch s).localId then [] else s.requestsOut n,
        notices := s.notices ++ [.closed (ch s).localId] } := by
  intro t ht
  cases ht with
  | retire other _ known =>
    have eq := single_channel single known
    subst other
    rfl

theorem step33 : impl.step (config, s32) (.answerRequest 0 true) = some (.none, (config, s33)) := by
  have hs := EngineStep.answerRequest (c := config) s32 (ch s32) true (by decide +kernel) (by unfold readyRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
  apply step_eq config_valid hs
  exact unique_enabled hs (answerRequest_det _ rfl 0 true) (by simp) (by simp) (by decide +kernel)

theorem step34 : impl.step (config, s33) .flushService = some (.none, (config, s34)) :=
  flush_service_step _ (.channelSuccess 7) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step35 : impl.step (config, s34) (.transmitted s33.sendEpoch (packetBytes s33 (.channelSuccess 7))) =
    some (.none, (config, s35)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step36 : impl.step (config, s35) (.receive (incoming (.channelData 0 data))) =
    some (.none, (config, s36)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step37 : impl.step (config, s36) .process = some (.none, (config, s37)) := by
  have hs := EngineStep.process (c := config) s36 (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
  apply step_eq config_valid hs
  apply unique_enabled hs ?_ (by simp) (by simp) (by decide +kernel)
  intro t ht
  cases ht with
  | process => rfl
  | excessError p tail other bytes kind _ _ head _ _ known message excess =>
    have inbox : s36.inbox = [⟨incoming (.channelData 0 data), 8, true, .other⟩] := rfl
    rw [inbox] at head
    cases head
    have eq := single_channel (s := s36) rfl known
    subst other
    cases kind with
    | none =>
      have eq : data = bytes := (Msg.channelData.inj message).2
      subst bytes
      have small : data.length ≤ (ch s36).receiveWindow := by decide +kernel
      exact False.elim (Nat.not_lt_of_ge small excess)
    | some k => cases message

theorem step38 : impl.step (config, s37) (.read 0 data.length) = some (.none, (config, s38)) := by
  have hs := EngineStep.read (c := config) s37 (ch s37) data.length none data [] (by unfold noticeRoom; decide +kernel) rfl rfl
    ⟨by decide +kernel, le_refl _⟩
  apply step_eq config_valid hs
  exact unique_enabled hs (read_det _ rfl 0 data.length) (by simp) (by simp) (by decide +kernel)

theorem step39 : impl.step (config, s38) (.receive (incoming (.channelEof 0))) =
    some (.none, (config, s39)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step40 : impl.step (config, s39) .process = some (.none, (config, s40)) :=
  process_plain_step _ ⟨incoming (.channelEof 0), 9, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem step41 : impl.step (config, s40) (.deliverEof 0) = some (.none, (config, s41)) := by
  have hs := EngineStep.deliverEof (c := config) s40 (ch s40) (by unfold noticeRoom; decide +kernel) rfl rfl rfl rfl
  apply step_eq config_valid hs
  exact unique_enabled hs (eof_det _ rfl 0) (by simp) (by simp) (by decide +kernel)

theorem step42 : impl.step (config, s41) (.programExit 0 (.exitStatus 0)) =
    some (.none, (config, s42)) := by
  have hs := EngineStep.programExit (c := config) s41 (ch s41) (.exitStatus 0)
    (by decide +kernel) (by unfold readyRoom; decide +kernel) rfl ⟨rfl, rfl⟩ rfl rfl (Or.inl ⟨0, rfl⟩)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid ChanReq.SendValid; decide +kernel))
    (by decide +kernel)
  apply step_eq config_valid hs
  exact unique_enabled hs (exit_det _ rfl 0 (.exitStatus 0)) (by simp) (by simp) (by decide +kernel)

theorem step43 : impl.step (config, s42) .flushService = some (.none, (config, s43)) :=
  flush_service_step _ (.channelRequest 7 false (.exitStatus 0)) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid ChanReq.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step44 : impl.step (config, s43)
    (.transmitted s42.sendEpoch (packetBytes s42 (.channelRequest 7 false (.exitStatus 0)))) =
    some (.none, (config, s44)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step45 : impl.step (config, s44) (.closeAfterExit 0) = some (.none, (config, s45)) := by
  have hs := EngineStep.closeAfterExit (c := config) s44 (ch s44) (by decide +kernel) (by unfold readyBatchRoom; decide +kernel) rfl rfl rfl
  apply step_eq config_valid hs
  exact unique_enabled hs (close_det _ rfl 0) (by simp) (by simp) (by decide +kernel)

theorem step46 : impl.step (config, s45) .flushService = some (.none, (config, s46)) :=
  flush_service_step _ (.channelClose 7) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (cdecide_iff.mpr (by unfold MaySend Msg.SendValid; decide +kernel))
    (by decide +kernel) rfl (by decide +kernel)

theorem step47 : impl.step (config, s46) (.transmitted s45.sendEpoch (packetBytes s45 (.channelClose 7))) =
    some (.none, (config, s47)) :=
  account_step _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step48 : impl.step (config, s47) (.receive (incoming (.channelClose 0))) =
    some (.none, (config, s48)) :=
  receive_step _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem step49 : impl.step (config, s48) .process = some (.none, (config, s49)) :=
  process_plain_step _ ⟨incoming (.channelClose 0), 10, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel)

theorem step50 : impl.step (config, s49) (.retire 0) = some (.none, (config, s50)) := by
  have hs := EngineStep.retire (c := config) s49 (ch s49) (by unfold noticeRoom; decide +kernel) rfl ⟨rfl, rfl⟩ rfl (by intros; rfl)
  apply step_eq config_valid hs
  exact unique_enabled hs (retire_det _ rfl 0) (by simp) (by simp) (by decide +kernel)

noncomputable def states : List State :=
  [st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10,
   s11, s12, s13, s14, s15, s16, s17, s18, s19, s20,
   s21, s22, s23, s24, s25, s26, s27, s28, s29, s30,
   s31, s32, s33, s34, s35, s36, s37, s38, s39, s40,
   s41, s42, s43, s44, s45, s46, s47, s48, s49, s50]

noncomputable def inputs : List Input :=
  [.identify, .peerIdentification clientIdent, .rekey, .flushTransport,
   .transmitted 0 kexBytes, .receive ⟨.kexinit clientKex, clientKexPayload⟩,
   .receive (incoming (.kexdhInit clientE)), .flushTransport, .transmitted 0 replyBytes,
   .flushTransport, .transmitted st9.sendEpoch (packetBytes st9 .newkeys),
   .receive (incoming .newkeys), .receive (incoming (.serviceRequest serviceUserauth)),
   .process, .flushService, .transmitted s14.sendEpoch (packetBytes s14 (.serviceAccept serviceUserauth)),
   .receive (incoming login), .process, .flushService,
   .transmitted s18.sendEpoch (packetBytes s18 .userauthSuccess),
   .receive (incoming (.globalRequest true global)), .process, .answerGlobal false 0,
   .flushService, .transmitted s23.sendEpoch (packetBytes s23 .requestFailure),
   .receive (incoming (.channelOpen 7 65536 32768 .session)), .process, .answerOpen 0 true 1,
   .flushService, .transmitted s28.sendEpoch (packetBytes s28 (.channelOpenConfirmation 7 0 65536 32755 [])),
   .receive (incoming (.channelRequest 0 true .shell)), .process, .answerRequest 0 true,
   .flushService, .transmitted s33.sendEpoch (packetBytes s33 (.channelSuccess 7)),
   .receive (incoming (.channelData 0 data)), .process, .read 0 data.length,
   .receive (incoming (.channelEof 0)), .process, .deliverEof 0, .programExit 0 (.exitStatus 0),
   .flushService, .transmitted s42.sendEpoch (packetBytes s42 (.channelRequest 7 false (.exitStatus 0))),
   .closeAfterExit 0, .flushService, .transmitted s45.sendEpoch (packetBytes s45 (.channelClose 7)),
   .receive (incoming (.channelClose 0)), .process, .retire 0]

theorem engine_steps (n : Nat) (within : n < 50) :
    impl.step (config, states.getD n st0) (inputs.getD n .drainTransport) =
      some (.none, (config, states.getD (n + 1) st0)) := by
  rcases n with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact Runs.step1
  · exact Runs.step2
  · exact Runs.step3
  · exact Runs.step4
  · exact Runs.step5
  · exact Runs.step6
  · exact Runs.step7
  · exact Runs.step8
  · exact Runs.step9
  · exact Runs.step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25
  · exact step26
  · exact step27
  · exact step28
  · exact step29
  · exact step30
  · exact step31
  · exact step32
  · exact step33
  · exact step34
  · exact step35
  · exact step36
  · exact step37
  · exact step38
  · exact step39
  · exact step40
  · exact step41
  · exact step42
  · exact step43
  · exact step44
  · exact step45
  · exact step46
  · exact step47
  · exact step48
  · exact step49
  · exact step50
  · omega

theorem reachable (n : Nat) (within : n ≤ 50) :
    Engine.Reachable impl config (config, states.getD n st0) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact .step (ih (by omega)) (engine_steps n (by omega))

#print axioms engine_steps
#print axioms reachable

theorem received_newkeys : s12.exchange = none ∧ s12.receiveEpoch = 1 ∧
    s12.receiveMaterial.isSome = true ∧ s12.closed = false := by decide +kernel

theorem authenticated : s20.auth.accepted = true ∧
    activeService s20 = some serviceConnection ∧ s20.auth.user = alice := by decide +kernel

theorem global_answered : s22.globalIn.length = 1 ∧ s23.globalIn = [] ∧
    s24.output.getLast?.map (fun o => match o with | .packet p => p.message | _ => .newkeys) =
      some .requestFailure := by decide +kernel

theorem channel_opened : (ch s30).confirmed = true ∧ (ch s30).peer = 7 ∧
    (ch s30).localId = 0 ∧ s30.channels.length = 1 := by decide +kernel

theorem request_answered : (ch s35).started = true ∧ s35.requestsIn 0 = [] ∧
    s34.output.getLast?.map (fun o => match o with | .packet p => p.message | _ => .newkeys) =
      some (.channelSuccess 7) := by decide +kernel

theorem data_delivered : (ch s37).buffered = [(none, data)] ∧
    (ch s38).buffered = [] ∧ s38.notices.getLast? = some (.data 0 none data) := ⟨rfl, rfl, rfl⟩

theorem eof_delivered : (ch s40).receivedEof = true ∧ (ch s40).eofDelivered = false ∧
    (ch s41).eofDelivered = true ∧ s41.notices.getLast? = some (.eof 0) := ⟨rfl, rfl, rfl, rfl⟩

theorem exit_closed : (ch s44).exitReported = true ∧ (ch s44).closing = false ∧
    (ch s47).sentClose = true ∧ (ch s49).receivedClose = true := by decide +kernel

theorem channel_retired : s50.channels = [] ∧ s50.requestsIn 0 = [] ∧
    s50.requestsOut 0 = [] ∧ s50.notices.getLast? = some (.closed 0) := ⟨rfl, rfl, rfl, rfl⟩

#print axioms received_newkeys
#print axioms authenticated
#print axioms global_answered
#print axioms channel_opened
#print axioms request_answered
#print axioms data_delivered
#print axioms eof_delivered
#print axioms exit_closed
#print axioms channel_retired

end SshSpec.Satisfiable.Session
