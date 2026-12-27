import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Log.ReleasedIn

/-! # `released_kept`: one appended entry that is no RELEASE keeps the `released` group

Closes `releasedIn (Inc.appendOwn inc [.entry e]).log = releasedIn inc.log` (or the same
read through `Obs.Kept`/`keptOf`, or with the log written `inc.log ++ [.entry e]`) for an
entry `e` that is visibly no RELEASE. -/

macro "released_kept" : tactic => `(tactic| first
  | exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h)
  | (rw [TcpLayerTopFrame.appendOwn_log]
     exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h))
  | (simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
     first
      | exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h)
      | (rw [TcpLayerTopFrame.appendOwn_log]
         exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h))))
