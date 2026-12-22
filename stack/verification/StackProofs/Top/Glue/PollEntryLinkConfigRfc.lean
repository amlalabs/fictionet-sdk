import StackProofs.Top.Glue.PollEntryLinkConfigNative
import StackProofs.Top.Glue.PollNetTraceLinkStationModel
import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Top.Deps.Macros
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Progress.NsKind
import LinkLayer.Lemmas.Progress.OwnNodup
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.BroadcastNative
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs

/-! # The link layer's form (`LinkLayerForm.linkConfigRfc`), by the names used here -/

namespace StackGlue.Poll

export LinkLayerForm (isIpv4BroadcastBool isIpv4BroadcastBool_eq_true_iff filterBroadcastArp
  filterBroadcastArp_eq_self broadcast4_iff_station_isIpv4Broadcast LinkConfigState
  effectiveConfig withBroadcasts_self effectiveConfig_start linkConfigInit LinkConfigEv
  LinkConfigStep linkConfigRfc LinkCrossed linkConfigRuns_of_normal linkConfigRuns_append_normal
  linkConfigKept_of_normal linkConfigKept_extend_normal linkConfigRuns_clock_eq_latest
  linkConfigRuns_nsKind linkConfigRuns_ownNodup)

end StackGlue.Poll
