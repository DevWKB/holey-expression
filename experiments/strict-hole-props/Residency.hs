{-# LANGUAGE OverloadedStrings #-}

{- | Runs one hole operation on an expression of many holes, and prints how
many holes of each kind the result has. Run it with @+RTS -s@ to see the
operation's maximum residency and allocation.
-}
module Main (main) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.HExp (HExp,
                           commitAll,
                           empty,
                           emptyHoles,
                           filled,
                           filledHoles,
                           plugAll,
                           plugSome,
                           pluggedHoles)
import Data.Text          (Text)
import System.Environment (getArgs)
import System.Exit        (die)
{- FOURMOLU_ENABLE -}

-- | How many holes each expression has.
holeCount :: Word
holeCount = 200000

-- | The indices of the holes.
holeIndices :: [Word]
holeIndices = [0 .. holeCount - 1]

-- | An expression of empty holes only.
emptyExpression :: HExp Text Text
emptyExpression = mconcat (map empty holeIndices)

-- | An expression of filled holes only.
filledExpression :: HExp Text Text
filledExpression =
    mconcat (map (\holeIndex -> filled holeIndex "x") holeIndices)

-- | The same filling for every hole.
plugWithX :: [Word] -> Word -> Maybe Text
plugWithX _ _ = Just "x"

-- | How many empty, filled and plugged holes an expression has.
kindCounts :: HExp Text Text -> (Int, Int, Int)
kindCounts expression =
    ( length (emptyHoles expression)
    , length (filledHoles expression)
    , length (pluggedHoles expression)
    )

main :: IO ()
main = do
    arguments <- getArgs
    case arguments of
        ["plugSome"] -> print . kindCounts $ plugSome emptyExpression plugWithX
        ["plugAll"] ->
            maybe
                (die "plugAll failed")
                (print . kindCounts)
                (plugAll emptyExpression plugWithX)
        ["commitAll"] -> print . kindCounts $ commitAll filledExpression
        ["build"] ->
            print (kindCounts emptyExpression, kindCounts filledExpression)
        _ -> die "usage: Residency (plugSome | plugAll | commitAll | build)"
