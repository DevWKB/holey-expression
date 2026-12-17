-- Distribution report for the holeyexp generators. Load with
-- stack ghci holeyexp:test:holey-expression-test, then
-- :add .claude/skills/generator-stats/Stats.hs and run Stats.main (all
-- generators) or Stats.views (matcher views).
module Stats (main, views, report, samples) where

import Data.HoleyExp.HExpInternal qualified as I
import Data.HoleyExp.Text
import Data.List (nub)
import Data.List.NonEmpty qualified as NE
import Data.Text qualified as DT
import Numeric.Natural (Natural)
import Test.QuickCheck
import Test.QuickCheck.HExp
import Text.Printf (printf)

-- | n values over sizes 0..99, as a 100-test run uses.
samples :: Int -> Gen a -> IO [a]
samples n g = generate (mapM (\i -> resize (i `mod` 100) g) [0 .. n - 1])

chunkTexts :: HExp Text Text -> [Text]
chunkTexts (I.HExp e _) = go e
  where
    go :: I.IHExp Text -> [Text]
    go (I.IChunk c) = [c]
    go (I.ICompose p _ r) = p : go r

occ :: HExp Text Text -> [Natural]
occ (I.HExp e _) = I.holeIndices e

runs :: HExp Text Text -> [Int]
runs (I.HExp e _) = map NE.length (I.holeRuns e)

fillTexts :: HExp Text Text -> [Text]
fillTexts e =
    [f | i <- filledHoles e, Just f <- [fillingInHole e i]]
        <> [f | i <- pluggedHoles e, Just f <- [holePlug e i]]

pct :: Int -> Int -> String
pct a b = printf "%5.1f%%" r
  where
    r :: Double
    r = 100 * fromIntegral a / fromIntegral (max 1 b)

bucket :: Int -> String
bucket n
    | n == 0 = "0"
    | n == 1 = "1"
    | n <= 3 = "2-3"
    | n <= 7 = "4-7"
    | n <= 15 = "8-15"
    | n <= 31 = "16-31"
    | otherwise = "32+"

hist :: [Int] -> String
hist xs =
    unwords
        [ b <> ":" <> pct (length (filter ((== b) . bucket) xs)) (length xs)
        | b <- ["0", "1", "2-3", "4-7", "8-15", "16-31", "32+"]
        ]

allKinds :: HExp Text Text -> Bool
allKinds e =
    not (null (unfilledHoles e))
        && not (null (filledHoles e))
        && not (null (pluggedHoles e))

report :: String -> [HExp Text Text] -> IO ()
report name es = do
    let n :: Int
        n = length es
        has :: (HExp Text Text -> Bool) -> Int
        has p = length (filter p es)
        line :: String -> String -> IO ()
        line l s = putStrLn ("  " <> l <> replicate (19 - length l) ' ' <> s)
        textLength :: HExp Text Text -> Int
        textLength = DT.length . renderWith FilledAsPlugged (const "")
    putStrLn ("== " <> name)
    line "hole occurrences" (hist (map (length . occ) es))
    line "distinct indices" (hist (map (length . nub . occ) es))
    line "empty holes" (hist (map (length . unfilledHoles) es))
    line "filled holes" (hist (map (length . filledHoles) es))
    line "plugged holes" (hist (map (length . pluggedHoles) es))
    line "has empty" (pct (has (not . null . unfilledHoles)) n)
    line "has filled" (pct (has (not . null . filledHoles)) n)
    line "has plugged" (pct (has (not . null . pluggedHoles)) n)
    line "has all three" (pct (has allKinds) n)
    line "run length >= 2" (pct (has (any (>= 2) . runs)) n)
    line "chunk lengths" (hist (map DT.length (concatMap chunkTexts es)))
    line "filling lengths" (hist (map DT.length (concatMap fillTexts es)))
    line "total text length" (hist (map textLength es))

main :: IO ()
main = do
    let k :: Int
        k = 1000
        run :: String -> Gen (HExp Text Text) -> IO ()
        run name g = samples k g >>= report name
    run "genHExp" genHExp
    run "genPluggedHExp" genPluggedHExp
    run "genSomePluggedHExp" genSomePluggedHExp
    run "genLinear" genLinear
    run "genLinearDelimited" genLinearDelimited
    run "genReachable" genReachable

data Out = P | D | F
    deriving (Eq, Show)

-- | The matcher views that NormalFormSpec builds from reachable schemas.
views :: IO ()
views = do
    rs <- samples 1000 $ do
        s <- genReachable :: Gen (HExp Text Text)
        let t :: Text
            t = renderWith FilledAsPlugged (const "x") s
        k <- choose (0, DT.length t)
        fin <- arbitrary
        let r :: IncResult Text Text
            r = matchIncrementalWith s Right (DT.take k t)
        pure (if fin then finishIncremental r else r)
    let o :: IncResult Text Text -> Out
        o IncPartial{} = P
        o IncDone{} = D
        o IncFail{} = F
        os :: [Out]
        os = map o rs
        share :: Out -> String
        share x = pct (length (filter (== x) os)) (length os)
    putStrLn "== matcher views"
    putStrLn ("  partial/done/fail  " <> unwords (map share [P, D, F]))
    report "view prefixes" (map incPrefix rs)
